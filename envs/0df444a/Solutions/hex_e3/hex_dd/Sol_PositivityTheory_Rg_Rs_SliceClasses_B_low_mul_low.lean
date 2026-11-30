-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.SliceClasses.B_low_mul_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:58:10.590263+00:00
-- url     : https://prove2.me/submissions/3074441e-5165-4e5c-a38f-a5d922a14d4c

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
theorem _root_.solution (hpq : p < q) (b : {x : PPos n {p, q} // ¬ IsTop p x} → R) : B_low b * B_low b = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : B_low b i k = 0
  · rw [h, zero_mul]
  · by_cases h' : B_low b k j = 0
    · rw [h', mul_zero]
    · have := B_low_apply_ne hpq b h
      have := B_low_apply_ne hpq b h'
      omega
end PositivityTheory.Rg.Rs.SliceClasses
