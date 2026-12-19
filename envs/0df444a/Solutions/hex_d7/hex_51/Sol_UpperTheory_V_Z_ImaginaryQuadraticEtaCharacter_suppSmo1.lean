-- Prove2me | solution 1 for UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.suppSmo1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:00:34.077375+00:00
-- url     : https://prove2.me/submissions/ca46c4c9-dd23-406b-b7e5-352f4dbf838c

import Definitions.hex_45.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_Bridge
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_cc.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_SuppSmo1
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRepresentation_ext
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_72.hex_45.Thm_UpperTheory_V_Af_strongMultOneC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
theorem _root_.solution :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.SuppSmo1 := by
  intro K _ _ _ π π' h t v hw
  have e : π = π' := GlobalTheory.CuspRep.CuspSub.ext (UpperTheory.V.Af.strongMultOneC K 1 π π' h)
  exact e ▸ hw
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
