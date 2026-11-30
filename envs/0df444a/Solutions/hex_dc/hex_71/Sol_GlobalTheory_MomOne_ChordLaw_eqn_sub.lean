-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.eqn_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:53.36082+00:00
-- url     : https://prove2.me/submissions/a25060dd-1dd5-4939-af03-1148ecb06b0e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open MvPowerSeries
variable {R : Type} [CommRing R] {σ : Type}
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution {A : Type} [CommRing A] {W : WeierstrassCurve A} {u₀ w₀ u₁ w₁ : A}
    (h₀ : eqn W u₀ w₀ = 0) (h₁ : eqn W u₁ w₁ = 0) :
    (1 - W.a₁ * u₁ - W.a₂ * u₁ ^ 2 - W.a₃ * (w₀ + w₁) - W.a₄ * u₁ * (w₀ + w₁)
      - W.a₆ * (w₀ ^ 2 + w₀ * w₁ + w₁ ^ 2)) * (w₀ - w₁) =
    (u₀ ^ 2 + u₀ * u₁ + u₁ ^ 2 + W.a₁ * w₀ + W.a₂ * (u₀ + u₁) * w₀ + W.a₄ * w₀ ^ 2) * (u₀ - u₁) := by
  simp only [eqn] at *
  linear_combination h₁ - h₀
end GlobalTheory.MomOne.ChordLaw
