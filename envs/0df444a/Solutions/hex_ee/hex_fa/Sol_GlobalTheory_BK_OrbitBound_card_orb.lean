-- Prove2me | solution 1 for GlobalTheory.BK.OrbitBound.card_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:33.668525+00:00
-- url     : https://prove2.me/submissions/71b9bfe6-c830-491c-a458-dd912e92f338

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_BK_OrbitBound_iter_mul
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu
namespace GlobalTheory.BK.OrbitBound
theorem _root_.solution (x : ZMod e) : (orb u x).card = minimalPeriod (fun y => u * y) x := by
  rw [orb, card_image_of_injOn, card_range]
  rw [coe_range]
  intro i hi j hj h
  refine iterate_injOn_Iio_minimalPeriod hi hj ?_
  simp only [iter_mul]
  exact h
end GlobalTheory.BK.OrbitBound
