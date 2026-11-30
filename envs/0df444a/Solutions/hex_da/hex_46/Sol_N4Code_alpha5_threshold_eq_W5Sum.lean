-- Prove2me | solution 1 for N4Code.alpha5_threshold_eq_W5Sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:08.775956+00:00
-- url     : https://prove2.me/submissions/2640d714-6f10-442b-b362-d6cca4bde72b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_ad.hex_4c.Thm_N4Code_w5_eq_w5Arg_of_Y5WeightCond
import Theorems.hex_08.hex_d5.Thm_N4Code_w5Arg_mem_Icc_of_W5mem
import Theorems.hex_a8.hex_c2.Thm_N4Code_Y5WeightCond_dRow3Less_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (d : ℕ) (hd : 1 ≤ d)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (h1 : count C 1 = 1)
    (h35 : count C 3 ≤ count C 5) :
    (∑ w3 ∈ Finset.Icc 0 (count C 3),
       ∑ w5 ∈ Finset.Icc 0 (count C 5),
         ∑ w6 ∈ Finset.Icc 0 (count C 6),
           if Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d then
             Nat.choose (count C 3) w3 * Nat.choose (count C 5) w5 *
               Nat.choose (count C 6) w6
           else 0)
    = W5Sum C d := by
  unfold W5Sum
  apply Finset.sum_congr rfl; intro w3 hw3
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w6 hw6
  have hw3le : w3 ≤ count C 3 := (Finset.mem_Icc.mp hw3).2
  have hw6le : w6 ≤ count C 6 := (Finset.mem_Icc.mp hw6).2
  by_cases hW : W5mem C d w3 w6
  · rw [if_pos hW]
    refine (Finset.sum_eq_single (w5Arg C w6) ?_ ?_).trans ?_
    · intro w5 hw5mem hne
      by_cases hcond : Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d
      · have hw5eq : w5 = w5Arg C w6 :=
          w5_eq_w5Arg_of_Y5WeightCond C w3 w5 w6 hpar35 hcond.1
        exact False.elim (hne hw5eq)
      · rw [if_neg hcond]
    · intro hnot
      have hmem : w5Arg C w6 ∈ Finset.Icc 0 (count C 5) :=
        w5Arg_mem_Icc_of_W5mem C d w3 w6 hpar35 h35 hw3le hW
      exact False.elim (hnot hmem)
    · have hcond : Y5WeightCond C w3 (w5Arg C w6) w6 ∧
          dRow3Less C w3 (w5Arg C w6) w6 d := by
        have hmem : w5Arg C w6 ∈ Finset.Icc 0 (count C 5) :=
          w5Arg_mem_Icc_of_W5mem C d w3 w6 hpar35 h35 hw3le hW
        have hw5le : w5Arg C w6 ≤ count C 5 := (Finset.mem_Icc.mp hmem).2
        exact (Y5WeightCond_dRow3Less_iff C d w3 (w5Arg C w6) w6 hd hpar35 hpar36
          htotal h1 h35 hw3le hw5le hw6le).2 ⟨rfl, hW⟩
      rw [if_pos hcond]
  · rw [if_neg hW]
    apply Finset.sum_eq_zero
    intro w5 hw5mem
    by_cases hcond : Y5WeightCond C w3 w5 w6 ∧ dRow3Less C w3 w5 w6 d
    · have hw5le : w5 ≤ count C 5 := (Finset.mem_Icc.mp hw5mem).2
      have hiff := Y5WeightCond_dRow3Less_iff C d w3 w5 w6 hd hpar35 hpar36 htotal h1
        h35 hw3le hw5le hw6le
      have hW' : W5mem C d w3 w6 := (hiff.1 hcond).2
      exact False.elim (hW hW')
    · rw [if_neg hcond]
end N4Code
