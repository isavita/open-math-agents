-- corrects: mo-492551
import Mathlib

-- https://mathoverflow.net/questions/492551
namespace OMA.S_mo_492551_c2

open scoped Manifold

theorem main :
    ∀ (C : Type) [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
      [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ, ℂ) 1 C]
      (g r n : ℕ) (L₁ L₂ : C → C → C → ℂ),
    let z := chartAt ℂ (M := C)
    let U := fun a : C => (z a).source
    let hol := fun (a : C) (f : C → ℂ) (x : C) =>
      DifferentiableAt ℂ (f ∘ (z a).symm) (z a x)
    -- Section coefficients satisfy s_a = T_ab s_b.
    let K := fun a b x : C => deriv ((z b) ∘ (z a).symm) (z a x)
    let root := fun T : C → C → C → ℂ =>
      (∀ a b x : C, x ∈ U a → x ∈ U b →
        hol a (T a b) x ∧ T a b x ≠ 0 ∧ T a b x ^ 2 = K a b x) ∧
      (∀ a b c x : C, x ∈ U a → x ∈ U b → x ∈ U c →
        T a b x * T b c x = T a c x)
    let sec := fun (T : C → C → C → ℂ) (s : C → C → ℂ) =>
      (∀ a x : C, x ∈ U a → hol a (s a) x) ∧
      (∀ a b x : C, x ∈ U a → x ∈ U b → s a x = T a b x * s b x)
    let dimH := fun (T : C → C → C → ℂ) (k : ℕ) =>
      ∃ B : Fin k → C → C → ℂ, (∀ i, sec T (B i)) ∧
        ∀ s, sec T s → ∃! c : Fin k → ℂ, ∀ a x : C, x ∈ U a →
          s a x = ∑ i, c i * B i a x
    let veryAmple := fun T : C → C → C → ℂ =>
      (∀ x : C, ∃ s, sec T s ∧ s x x ≠ 0) ∧
      (∀ x y : C, x ≠ y → ∃ s, sec T s ∧ s x x = 0 ∧ s y y ≠ 0) ∧
      (∀ x : C, ∃ s, sec T s ∧ s x x = 0 ∧
        deriv (s x ∘ (z x).symm) (z x x) ≠ 0)
    let m := (g - 2) / (r - 1)
    let ε := (g - 2) % (r - 1)
    3 ≤ g → dimH K g → g = 3 * r →
    root L₁ → root L₂ → veryAmple L₁ → veryAmple L₂ →
    dimH L₁ (r + 1) → dimH L₂ n → n ≤ r + 1 →
    2 ≤ r → g = m.choose 2 * (r - 1) + m * ε →
    n = r + 1 := by sorry

end OMA.S_mo_492551_c2
