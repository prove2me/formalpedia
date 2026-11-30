-- Prove2me | solution 1 for GlobalTheory.MomOne.TaylorRead.tay_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:39:33.465534+00:00
-- url     : https://prove2.me/submissions/e4173e1c-22eb-4297-9250-0f12fb76cc00

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TaylorRead
namespace GlobalTheory.MomOne.TaylorRead
theorem _root_.solution {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 0] G) : tay F = tay G := by
  ext n
  simp only [tay, coeff_mk]
  rw [h.iteratedDeriv_eq n]
end GlobalTheory.MomOne.TaylorRead
