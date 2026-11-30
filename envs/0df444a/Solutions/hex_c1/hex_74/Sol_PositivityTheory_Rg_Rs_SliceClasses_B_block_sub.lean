-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.B_block_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:51:30.823792+00:00
-- url     : https://prove2.me/submissions/eb8812e0-1544-4400-944b-1e82b8f8a63e

import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
import Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
import Theorems.hex_4d.hex_01.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_low_apply_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {p q : ℕ} {R : Type*} [CommRing R]
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution (hpq : p < q) (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) (A : UPos n p → R) :
    blockEntry (A - B_ell b A) = blockEntry A - blockEntry A * B_low b := by
  ext i j
  rw [Matrix.sub_apply, blockEntry_apply, blockEntry_apply]
  split_ifs with h
  · rfl
  · rw [zero_sub, eq_comm, neg_eq_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h' : B_low b k j = 0
    · rw [h', mul_zero]
    · have := B_low_apply_ne hpq b h'
      rw [blockEntry_apply, dif_neg (by omega), zero_mul]
end PositivityTheory.Rg.Rs.SliceClasses
