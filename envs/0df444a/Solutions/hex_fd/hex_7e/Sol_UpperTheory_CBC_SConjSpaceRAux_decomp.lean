-- Prove2me | solution 1 for UpperTheory.CBC.SConjSpaceRAux.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T11:02:56.438295+00:00
-- url     : https://prove2.me/submissions/b2a7687e-ef0b-4e19-8ebd-ca96e02280e7

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
import Theorems.hex_b2.hex_75.Thm_UpperTheory_CBC_SConjSpaceRAux_pInf_sFin
import Theorems.hex_53.hex_ad.Thm_UpperTheory_CBC_SConjSpaceRAux_pFin_sFin
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceRAux
open UpperTheory.V.TR
open GlobalTheory.CuspRep (Ad Af GA pFin sFin finGL ratGL cornerGL map_cornerGL_of_zero IsCuspidal ratN unip BlockIx pFin_finGL)
open GlobalTheory.BarPull (map_map_comm continuous_mapGL map_unip)
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M]
namespace UpperTheory.CBC.SConjSpaceRAux
theorem _root_.solution (x : Ad M) : sInf M (pInf M x) + sFin M (pFin M x) = x :=
  ad_ext (by rw [map_add, pInf_sInf, pInf_sFin, add_zero]) (by rw [map_add, pFin_sInf, pFin_sFin, zero_add])
end UpperTheory.CBC.SConjSpaceRAux
