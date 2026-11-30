-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.two_lift_splitting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:39.815858+00:00
-- url     : https://prove2.me/submissions/48038f8f-4341-4dd2-a4ce-2075963ad2d0

import Mathlib

namespace RLT136LS

/-- sign `(-1)^b`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- Fiber-symmetric functions: the lifted adjacency acts as the base adjacency. -/
theorem lift_symmetric {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool)
    (h : V → ℂ) (t : V) (b : Bool) :
    (∑ j, (fun x : V × Bool => h x.1) (f j t, xor b (β t j))) = ∑ j, h (f j t) := rfl

/-- Fiber-antisymmetric functions: the lifted adjacency acts as the signed adjacency. -/
theorem lift_antisymmetric {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool)
    (h : V → ℂ) (t : V) (b : Bool) :
    (∑ j, (fun x : V × Bool => sgn x.2 * h x.1) (f j t, xor b (β t j))) =
      sgn b * ∑ j, sgn (β t j) * h (f j t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sgn_xor]; ring

/-- Every function on the lift is the sum of a fiber-symmetric and a fiber-antisymmetric part. -/
theorem lift_decompose {V : Type} (H : V × Bool → ℂ) :
    ∃ hs ha : V → ℂ, ∀ x, H x = hs x.1 + sgn x.2 * ha x.1 := by
  refine ⟨fun t => (H (t, false) + H (t, true)) / 2, fun t => (H (t, false) - H (t, true)) / 2, ?_⟩
  rintro ⟨t, b⟩
  cases b <;> simp [sgn] <;> ring

end RLT136LS

theorem solution :
    ∀ {V : Type} {d : ℕ} (f : Fin d → V → V) (β : V → Fin d → Bool),
      (∀ (h : V → ℂ) (t : V) (b : Bool),
        (∑ j, (fun x : V × Bool => h x.1) (f j t, xor b (β t j))) = ∑ j, h (f j t)) ∧
      (∀ (h : V → ℂ) (t : V) (b : Bool),
        (∑ j, (fun x : V × Bool => (if x.2 then (-1 : ℂ) else 1) * h x.1) (f j t, xor b (β t j))) =
          (if b then (-1 : ℂ) else 1) * ∑ j, (if β t j then (-1 : ℂ) else 1) * h (f j t)) ∧
      (∀ H : V × Bool → ℂ, ∃ hs ha : V → ℂ,
        ∀ x, H x = hs x.1 + (if x.2 then (-1 : ℂ) else 1) * ha x.1) := by
  intro V d f β
  refine ⟨fun h t b => RLT136LS.lift_symmetric f β h t b,
    fun h t b => RLT136LS.lift_antisymmetric f β h t b,
    fun H => RLT136LS.lift_decompose H⟩
