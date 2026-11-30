-- Prove2me | solution 1 for Formalism.L2.S.S7.UnfoldingVolume.UnfoldVol_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:38:26.692279+00:00
-- url     : https://prove2.me/submissions/ea50152e-4d39-4fbb-bea8-f247b256939d

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Theorems.hex_5a.hex_7b.Thm_Formalism_L2_S_S7_UnfoldingVolume_unfold_eq
import Theorems.hex_fc.hex_01.Thm_Formalism_L2_S_S7_UnfoldingVolume_classReps_exists
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingVolume
namespace Formalism.L2.S.S7.UnfoldingVolume
theorem _root_.solution (hB : Formalism.L2.SG.LitS.BorelClassFinite) (hE : FundInfExists) : UnfoldVol := by
  intro I μf _ _ fund hfund
  obtain ⟨ys, hys⟩ := classReps_exists I hB
  exact ⟨ys, hys, ⟨fun y => (hE I y).choose, fun y _ => (hE I y).choose_spec⟩,
    fun D hD => unfold_eq I μf fund hfund ys hys D hD⟩
end Formalism.L2.S.S7.UnfoldingVolume
