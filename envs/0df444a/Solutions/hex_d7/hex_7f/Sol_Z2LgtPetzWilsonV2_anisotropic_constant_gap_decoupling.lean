-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.anisotropic_constant_gap_decoupling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:25:30.524587+00:00
-- url     : https://prove2.me/submissions/f32e9603-6b54-4702-beda-5fe907683967

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (g d : Int) (hd : d ≠ 0) :
    singlePlaquetteFlipEnergy (g - d) (g + d) = singlePlaquetteFlipEnergy g g ∧
    (g - d) * (g + d) + d * d = g * g ∧
    (g - d) * (g + d) < g * g := by
  unfold singlePlaquetteFlipEnergy
  have hprod : (g - d) * (g + d) = g * g - d * d := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hcomm : d * g = g * d := Int.mul_comm d g
    rw [hcomm]
    omega
  have hd2 : 0 < d * d := by
    by_cases hpos : 0 < d
    · exact Int.mul_pos hpos hpos
    · have hneg : d < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg hneg hneg
  refine ⟨by omega, by omega, by omega⟩
