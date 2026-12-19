-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7.ideleModule_finiteEmbedding_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T16:33:25.461478+00:00
-- url     : https://prove2.me/submissions/bb792da9-ddb7-4fb4-84b9-d5e7d2ddac72

import Definitions.hex_c5.hex_ae.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_SExpDefs
import Definitions.hex_e9.hex_5b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleFiniteEmbeddingUnit
import Theorems.hex_94.hex_4f.Thm_UpperTheory_HilbertEisensteinWeightOne_FourierExpansionEisenstein_L7_norm_unit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_5c.hex_54.Thm_Formalism_MainNotions_BridgeLemVR_norm_unit
import Theorems.hex_d6.hex_4e.Thm_Formalism_MainNotions_ExistsIdealDenominator_norm_unit
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_68.hex_90.Thm_GlobalTheory_BetaAdd_norm_unit
import Theorems.hex_d8.hex_90.Thm_GlobalTheory_CoefEmbed_norm_unit
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_9a.hex_cd.Thm_GlobalTheory_Ex_IntVal_norm_unit
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit
import Theorems.hex_48.hex_ba.Thm_GlobalTheory_Proof_SemisimpleRepresentationIntegralConjugate_norm_unit
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_66.hex_53.Thm_GlobalTheory_UnitTheta_norm_unit
import Theorems.hex_43.hex_14.Thm_GlobalTheory_ZH_GeoModel_norm_unit
import Theorems.hex_24.hex_65.Thm_GlobalTheory_ZH_PsiForm_norm_unit
import Theorems.hex_26.hex_ee.Thm_GroundTheory_Global_IdeleGroup_ideleModule_finiteEmbedding
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Base
open scoped Matrix
open MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup UpperTheory.V.Sd UpperTheory.V.Published
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein
open UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
namespace UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
theorem _root_.solution (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ)
    (hx : IsUnitAt w x) : ideleModule F (finiteEmbedding w x) = 1 :=
  Subtype.ext (by rw [ideleModule_finiteEmbedding, norm_unit w x hx]; rfl)
end UpperTheory.HilbertEisensteinWeightOne.FourierExpansionEisenstein.L7
