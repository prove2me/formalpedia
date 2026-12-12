-- Prove2me | solution 1 for Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.hamming_low_r_higher_rank_all_t
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:21:15.738357+00:00
-- url     : https://prove2.me/submissions/67a8f298-5d7e-49da-ad35-57a87b1076ed

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
import Theorems.hex_0b.hex_e7.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_evalPoly_pos_of_strictPosBool
import Theorems.hex_57.hex_11.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_factNat_pos
import Theorems.hex_77.hex_5e.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_hammingEven_eval_eq
import Theorems.hex_72.hex_a6.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_hammingOdd_eval_eq
import Theorems.hex_c3.hex_c0.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_pos_of_pos_mul_pos

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem solution :
    ((hammingEvenDiffPoly 3).length = 4 ∧ (hammingEvenDiffPoly 4).length = 5 ∧
     (hammingOddDiffPoly 3).length = 4 ∧ (hammingOddDiffPoly 4).length = 5) ∧
    (∀ r ∈ ([3, 4] : List Nat), ∀ t : Nat,
      let j := r + t
      (2 * (j : Int) + 2) * (binomNat (2 * j) r : Int) <
        (powNat 2 r : Int) *
          ((binomNat (j - 1) r : Int) * (j : Int) + (binomNat j r : Int) * ((j : Int) + 1) +
           (binomNat (2 * j) r : Int)) ∧
      (2 * (j : Int) + 2) * (binomNat (2 * j + 1) r : Int) <
        (powNat 2 r : Int) *
          ((binomNat j r : Int) * (2 * (j : Int) + 1) + (binomNat (2 * j + 1) r : Int))) := by
  have hdeg : (hammingEvenDiffPoly 3).length = 4 ∧ (hammingEvenDiffPoly 4).length = 5 ∧
      (hammingOddDiffPoly 3).length = 4 ∧ (hammingOddDiffPoly 4).length = 5 := by decide
  have hpos3e : polyStrictPosBool (hammingEvenDiffPoly 3) = true := by decide
  have hpos4e : polyStrictPosBool (hammingEvenDiffPoly 4) = true := by decide
  have hpos3o : polyStrictPosBool (hammingOddDiffPoly 3) = true := by decide
  have hpos4o : polyStrictPosBool (hammingOddDiffPoly 4) = true := by decide
  refine ⟨hdeg, ?_⟩
  intro r hr t
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpos3e t
      rw [hammingEven_eval_eq 3 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (factNat_pos 3) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpos3o t
      rw [hammingOdd_eval_eq 3 t] at hp
      have hd := pos_of_pos_mul_pos (factNat_pos 3) hp
      omega
  · constructor
    · have hp := evalPoly_pos_of_strictPosBool _ hpos4e t
      rw [hammingEven_eval_eq 4 t (by omega)] at hp
      have hd := pos_of_pos_mul_pos (factNat_pos 4) hp
      omega
    · have hp := evalPoly_pos_of_strictPosBool _ hpos4o t
      rw [hammingOdd_eval_eq 4 t] at hp
      have hd := pos_of_pos_mul_pos (factNat_pos 4) hp
      omega
