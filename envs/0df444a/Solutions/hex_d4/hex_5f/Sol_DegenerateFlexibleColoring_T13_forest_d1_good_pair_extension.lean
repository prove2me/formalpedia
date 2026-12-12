-- Prove2me | solution 1 for DegenerateFlexibleColoring.T13_forest_d1_good_pair_extension
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:49:23.223068+00:00
-- url     : https://prove2.me/submissions/e25ee097-a08d-4e84-9f2e-9595ff309ba5

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (c1 c2 u1 u2 r : Nat)
    (hc : c1 ≠ c2) (hu : u1 ≠ u2) (hr : r = c1 ∨ r = c2) :
    ∃ v1 v2 : Nat,
      (v1 = c1 ∨ v1 = c2) ∧ (v2 = c1 ∨ v2 = c2) ∧
      v1 ≠ v2 ∧ v1 ≠ u1 ∧ v2 ≠ u2 ∧ (v1 = r ∨ v2 = r) := by
  cases Nat.decEq c1 u1 with
  | isTrue h1 =>
    -- c1 = u1, so u2 != c1; pick v1 = c2, v2 = c1!
    refine ⟨c2, c1, Or.inr rfl, Or.inl rfl, hc.symm, ?_, ?_, ?_⟩
    · intro heq; exact hc (h1.trans heq.symm)
    · intro heq; exact hu (h1.symm.trans heq)
    · rcases hr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  | isFalse h1 =>
    cases Nat.decEq c2 u2 with
    | isTrue h2 =>
      -- c2 = u2, so u1 != c2; wait: we know c1 != u1 too, so c2 != u1 (since u1 != u2 = c2)!
      -- Pick v1 = c2, v2 = c1!
      refine ⟨c2, c1, Or.inr rfl, Or.inl rfl, hc.symm, ?_, ?_, ?_⟩
      · intro heq; exact hu (heq.symm.trans h2)
      · intro heq; exact hc (heq.trans h2.symm)
      · rcases hr with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    | isFalse h2 =>
      -- c1 != u1 AND c2 != u2 -> pick v1 = c1, v2 = c2!
      refine ⟨c1, c2, Or.inl rfl, Or.inr rfl, hc, h1, h2, ?_⟩
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
