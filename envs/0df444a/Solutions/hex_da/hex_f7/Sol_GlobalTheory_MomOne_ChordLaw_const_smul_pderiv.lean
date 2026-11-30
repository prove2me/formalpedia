-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.const_smul_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:25.65656+00:00
-- url     : https://prove2.me/submissions/75ae926c-ea04-4cfc-a1a7-41733c288b78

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
theorem _root_.solution (W : WeierstrassCurve R) (a : MvPowerSeries σ R) (i : σ) :
    Const (a • pderiv R i) (up σ W) := by
  simp [Const, pderiv_C]
end GlobalTheory.MomOne.ChordLaw
