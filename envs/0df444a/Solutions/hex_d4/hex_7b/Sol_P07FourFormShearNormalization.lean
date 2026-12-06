-- Prove2me | solution 1 for P07FourFormShearNormalization
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:45:45.531586+00:00
-- url     : https://prove2.me/submissions/08499c7a-5a4d-410a-a752-1a470a34fd9e

import Definitions.hex_15.hex_9a.Def_P07NormalizationShears
import Mathlib.Tactic.NormNum
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07FourForm.Normalize

theorem shear_involutive (g : Support → Field) (a b : Fin 8) (c : Field) :
    shear (shear g a b c) a b c = g := by
  have htwo (x : Field) : x + x = 0 := by
    rw [← two_mul]
    have h : (2 : Field) = 0 := by decide
    rw [h, zero_mul]
  funext s
  by_cases h : b ∈ s ∧ a ∉ s
  · simp [shear, h, add_assoc, htwo]
  · simp [shear, h]

theorem shears_undo (coeff : Fin 8 → Fin 8 → Field)
    (ps : List (Fin 8 × Fin 8)) (g : Support → Field) :
    ps.reverse.foldl (fun h p => shear h p.1 p.2 (coeff p.1 p.2))
      (ps.foldl (fun h p => shear h p.1 p.2 (coeff p.1 p.2)) g) = g := by
  induction ps generalizing g with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append,
      List.foldl_nil]
    rw [ih, shear_involutive]


/-- The ordered elementary shears preserve the coefficient on the anchor. -/
theorem anchor (g : Support → Field) : normalize g A = g A := by
  simp [normalize, steps, shear, A]

/-- A nonzero anchor permits simultaneous annihilation of all (3,1) coefficients. -/
theorem mixed_three (g : Support → Field) (hA : g A = 1)
    (a b : Fin 8) (ha : a ∈ A) (hb : b ∉ A) :
    normalize g (insert b (A.erase a)) = 0 := by
  have htwo (x : Field) : x + x = 0 := by
    rw [← two_mul]
    have h : (2 : Field) = 0 := by decide
    rw [h, zero_mul]
  fin_cases a <;> fin_cases b <;> simp_all [A, normalize, steps, shear, htwo]

private theorem three_one_decomposition : ∀ s : Support,
    s.card = 4 → (s ∩ A).card = 3 →
    ∃ a b : Fin 8, a ∈ A ∧ b ∉ A ∧ s = insert b (A.erase a) := by decide

theorem all_mixed_three (g : Support → Field) (hA : g A = 1) :
    ∀ s : Support, s.card = 4 → (s ∩ A).card = 3 → normalize g s = 0 := by
  intro s hs hs3
  obtain ⟨a, b, ha, hb, rfl⟩ := three_one_decomposition s hs hs3
  exact mixed_three g hA a b ha hb

theorem normalization_reversible (g : Support → Field) :
    steps.reverse.foldl
      (fun h p => shear h p.1 p.2 (g (insert p.2 (A.erase p.1))))
      (normalize g) = g := by
  exact shears_undo (fun a b => g (insert b (A.erase a))) steps g

end P07FourForm.Normalize

theorem solution : ∀ g : P07FourForm.Normalize.Support → ZMod 2,
    g P07FourForm.Normalize.A = 1 →
    P07FourForm.Normalize.normalize g P07FourForm.Normalize.A = 1 ∧
    (∀ s : P07FourForm.Normalize.Support,
      s.card = 4 → (s ∩ P07FourForm.Normalize.A).card = 3 →
      P07FourForm.Normalize.normalize g s = 0) ∧
    P07FourForm.Normalize.steps.reverse.foldl
      (fun h p => P07FourForm.Normalize.shear h p.1 p.2
        (g (insert p.2 (P07FourForm.Normalize.A.erase p.1))))
      (P07FourForm.Normalize.normalize g) = g := by
  intro g hA
  exact ⟨by rw [P07FourForm.Normalize.anchor, hA],
    P07FourForm.Normalize.all_mixed_three g hA,
    P07FourForm.Normalize.normalization_reversible g⟩

#print axioms solution
