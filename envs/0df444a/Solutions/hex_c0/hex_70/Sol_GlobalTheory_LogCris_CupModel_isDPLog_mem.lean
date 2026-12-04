-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.isDPLog_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:08:03.934256+00:00
-- url     : https://prove2.me/submissions/5b62ef2e-dd1b-4cea-a792-5d64351a2e4d

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {v a : B}
    (h : IsDPLog δ v a) : a ∈ J := by
  obtain ⟨hv, N, -, rfl⟩ := h
  refine J.sum_mem fun n hn => J.mul_mem_left _ (δ.dpow_mem ?_ hv)
  rw [Finset.mem_Ico] at hn
  omega
end GlobalTheory.LogCris.CupModel
