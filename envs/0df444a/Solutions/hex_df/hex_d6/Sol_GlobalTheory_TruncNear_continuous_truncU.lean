-- Prove2me | solution 1 for GlobalTheory.TruncNear.continuous_truncU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:29:06.636645+00:00
-- url     : https://prove2.me/submissions/5e2dc693-a8ef-4878-80ef-302b1bcae8da

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_37.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedDataOpenNbhd
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_TruncNear_continuous_truncMat
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Filter Topology GlobalTheory.TruncFix
noncomputable section
open GlobalTheory GlobalTheory.TruncNear
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.TruncNear
theorem _root_.solution (T : Finset (Pl F)) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} :
    Continuous fun k : UA σ J => truncU T k := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  exact ⟨(continuous_truncMat _).comp (Units.continuous_val.comp continuous_subtype_val),
    (continuous_truncMat _).comp (Units.continuous_coe_inv.comp continuous_subtype_val)⟩
end GlobalTheory.TruncNear
