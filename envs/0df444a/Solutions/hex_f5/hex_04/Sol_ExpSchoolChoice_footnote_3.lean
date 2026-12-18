-- Prove2me | solution 1 for ExpSchoolChoice.footnote_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:33:31.859031+00:00
-- url     : https://prove2.me/submissions/1ae01a15-2d50-44d0-95dd-c6f25f09e114

import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
open SchoolChoice.TTC ExpSchoolChoice

set_option maxRecDepth 8192

theorem solution :
    (∀ (I S : Type) [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
        (q : S → ℕ) (P : I → Pref S) (μ : I → S),
        IsMatching q μ → IsRankEfficient q P μ → IsParetoEfficient q P μ) ∧
    (∃ (n m : ℕ) (q : Fin m → ℕ) (P : Fin n → Pref (Fin m)) (μ : Fin n → Fin m),
        IsMatching q μ ∧ IsParetoEfficient q P μ ∧ ¬ IsRankEfficient q P μ) := by
  constructor
  · intro I S _ _ _ _ q P μ _ opt
    rintro ⟨ν, hm, hw, j, hj⟩
    apply opt
    refine ⟨ν, hm, Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩⟩
    · exact Nat.add_le_add_right (hw i) 1
    · exact Nat.add_lt_add_right hj 1
  · refine ⟨4, 4, t2Cap, t2Pref, t2MuEADA, ?_, ?_, ?_⟩
    · unfold IsMatching
      decide
    · unfold IsParetoEfficient IsMatching
      decide +kernel
    · intro h
      apply h
      refine ⟨t2MuRM, ?_, ?_⟩
      · unfold IsMatching
        decide
      · decide
