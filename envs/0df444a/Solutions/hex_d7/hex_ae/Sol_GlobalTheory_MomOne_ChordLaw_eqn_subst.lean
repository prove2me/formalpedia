-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.eqn_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:30.426372+00:00
-- url     : https://prove2.me/submissions/23fb22c7-a5c8-4ac3-ab42-0b08c7aa004b

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_MomOne_ChordLaw_map_eqn
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_MomOne_ChordLaw_map_fu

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
theorem _root_.solution (W : WeierstrassCurve R) {g : MvPowerSeries σ R} (hg : constantCoeff g = 0)
    (a b : PowerSeries R) :
    PowerSeries.subst g (eqn (W.map PowerSeries.C) a b) =
      eqn (up σ W) (PowerSeries.subst g a) (PowerSeries.subst g b) ∧
    PowerSeries.subst g (fu (W.map PowerSeries.C) a b) =
      fu (up σ W) (PowerSeries.subst g a) (PowerSeries.subst g b) := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hg
  have hW : (W.map PowerSeries.C).map (PowerSeries.substAlgHom (R := R) hs).toRingHom = up σ W := by
    rw [WeierstrassCurve.map_map]
    congr 1
    ext1 r
    simp [PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
  have h1 := map_eqn (PowerSeries.substAlgHom (R := R) hs).toRingHom (W.map PowerSeries.C) a b
  have h2 := map_fu (PowerSeries.substAlgHom (R := R) hs).toRingHom (W.map PowerSeries.C) a b
  rw [hW] at h1 h2
  simpa [PowerSeries.coe_substAlgHom] using And.intro h1 h2
end GlobalTheory.MomOne.ChordLaw
