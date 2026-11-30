-- Prove2me | solution 1 for N4Code.alpha3_threshold_eq_W3Sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:30.005883+00:00
-- url     : https://prove2.me/submissions/8c3710e3-a354-444c-a484-b0fca16b3668

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_20.hex_1f.Thm_N4Code_w5_eq_w5ArgY3_of_Y3WeightCondB
import Theorems.hex_ff.hex_2c.Thm_N4Code_w5ArgY3_mem_Icc
import Theorems.hex_18.hex_4c.Thm_N4Code_Y3WeightCondB_dRow2Le_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ)
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) (h35 : count C 3 ≤ count C 5)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1) :
    (∑ w3 ∈ Finset.Icc 0 (count C 3),
       ∑ w5 ∈ Finset.Icc 0 (count C 5),
         ∑ w6 ∈ Finset.Icc 0 (count C 6),
           if Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d then
             Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
               Nat.choose (count C 6) w6
           else 0)
    = W3Sum C d := by
  unfold W3Sum
  apply Finset.sum_congr rfl; intro w3 hw3
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w6 hw6
  have hw3le : w3 ≤ count C 3 := (Finset.mem_Icc.mp hw3).2
  have hw6le : w6 ≤ count C 6 := (Finset.mem_Icc.mp hw6).2
  by_cases hW : W3mem C d w3 w6
  · rw [if_pos hW]
    refine (Finset.sum_eq_single (w5ArgY3 C w3) ?_ ?_).trans ?_
    · intro w5 hw5mem hne
      by_cases hcond : Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d
      · have hw5eq : w5 = w5ArgY3 C w3 :=
          w5_eq_w5ArgY3_of_Y3WeightCondB C w3 w5 w6 hpar53 h35 hcond.1
        exact False.elim (hne hw5eq)
      · rw [if_neg hcond]
    · intro hnot
      have hmem : w5ArgY3 C w3 ∈ Finset.Icc 0 (count C 5) :=
        w5ArgY3_mem_Icc C w3 hpar53 h35 hw3le
      exact False.elim (hnot hmem)
    · have hcond : Y3WeightCondB C w3 (w5ArgY3 C w3) w6 ∧
          dRow2Le C w3 (w5ArgY3 C w3) w6 d := by
        have hmem : w5ArgY3 C w3 ∈ Finset.Icc 0 (count C 5) :=
          w5ArgY3_mem_Icc C w3 hpar53 h35 hw3le
        have hw5le : w5ArgY3 C w3 ≤ count C 5 := (Finset.mem_Icc.mp hmem).2
        exact (Y3WeightCondB_dRow2Le_iff C d w3 (w5ArgY3 C w3) w6 hpar53 h35
          htotal h1 hw3le hw6le).2 ⟨rfl, hW⟩
      rw [if_pos hcond]
  · rw [if_neg hW]
    apply Finset.sum_eq_zero
    intro w5 hw5mem
    by_cases hcond : Y3WeightCondB C w3 w5 w6 ∧ dRow2Le C w3 w5 w6 d
    · have hiff := Y3WeightCondB_dRow2Le_iff C d w3 w5 w6 hpar53 h35 htotal h1 hw3le hw6le
      have hW' : W3mem C d w3 w6 := (hiff.1 hcond).2
      exact False.elim (hW hW')
    · rw [if_neg hcond]
end N4Code
