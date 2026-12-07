-- Prove2me | solution 1 for GlobalTheory.Cong.AutFormFix.isCompact_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:14.785645+00:00
-- url     : https://prove2.me/submissions/e4d6ebfa-31ec-4e68-8a6e-72a1945a528e

import Mathlib
import Definitions.hex_48.hex_7c.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_HasLevel
import Definitions.hex_77.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatchOfMatchOffTEmpty
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_40.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_Imports
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_a7.hex_a5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ArthurClozelStrongTC_7c0088e0946a8312
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_d9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOfNotApartOfNotSplit
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenSubgroupCharacterKernel
import Definitions.hex_f7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AutFormFixedByIntegralPointsAlmostAllPlaces
import Theorems.hex_29.hex_cd.Thm_GlobalTheory_BCT_GlobLev_continuous_finGL_ad
import Theorems.hex_d2.hex_d5.Thm_GlobalTheory_BCT_GlobLev_continuous_finPart
import Theorems.hex_48.hex_57.Thm_GlobalTheory_BCT_GlobLev_isClosedEmbedding_finU
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL
open GlobalTheory.Cong.AdaptLev
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.AutFormFix
open Matrix GlobalTheory.BCT.GlobLev GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.Cong.AutFormFix
theorem _root_.solution :
    IsCompact (((AdelicGLn.integralFiniteGL E a).comap (finPart E a) : Subgroup (finU E a)) : Set (finU E a)) := by
  have hO : IsOpen (((AdelicGLn.integralFiniteGL E a).comap (finPart E a) : Subgroup (finU E a)) : Set (finU E a)) :=
    (AdelicGLn.isOpen_integralFiniteGL E a).preimage continuous_finPart
  refine IsCompact.of_isClosed_subset (isClosedEmbedding_finU.isCompact_preimage
    ((AdelicGLn.isCompact_integralFiniteGL E a).image continuous_finGL_ad))
    (Subgroup.isClosed_of_isOpen _ hO) fun x hx => ⟨finPart E a x, hx, ?_⟩
  have h1 : GeneralLinearGroup.map (pInf E) ((x : UA E a) : GA E a) = 1 := x.2
  exact ga_ext (by rw [pInf_finGL, h1]) (by rw [pFin_finGL]; rfl)
end GlobalTheory.Cong.AutFormFix
