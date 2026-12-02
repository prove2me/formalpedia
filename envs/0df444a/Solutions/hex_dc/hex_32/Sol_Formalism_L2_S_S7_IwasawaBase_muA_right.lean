-- Prove2me | solution 1 for Formalism.L2.S.S7.IwasawaBase.muA_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:47:43.25249+00:00
-- url     : https://prove2.me/submissions/60b9bc28-cedc-4f1f-a009-9734da8c515b

import Definitions.hex_dc.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_WittLeviObjects
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_46.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_IwasawaBase
import Theorems.hex_8f.hex_20.Thm_Formalism_L2_SG_Closed_GfUnimod_holds
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.IwasawaBase
open MeasureTheory NumberField
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
variable (I : AutInst)
namespace Formalism.L2.S.S7.IwasawaBase
theorem _root_.solution (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure] : (I.muA μf).IsMulRightInvariant := by
  have : μf.IsMulRightInvariant := Formalism.L2.SG.Closed.GfUnimod_holds I μf
  exact rr_muA_right I μf
end Formalism.L2.S.S7.IwasawaBase
