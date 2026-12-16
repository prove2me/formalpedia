-- Prove2me | solution 1 for GlobalTheory.HCFinSmooth.normInf_bridge_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:35:41.952279+00:00
-- url     : https://prove2.me/submissions/5bd1c5da-870a-4f3d-a3f8-843e69dd3046

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModerateGrowthArchimedeanRestriction
import Theorems.hex_21.hex_a8.Thm_GlobalTheory_HCFinSmooth_archMat_bridge
import Theorems.hex_ec.hex_ee.Thm_GlobalTheory_HCFinSmooth_isCMExt_inst
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a0.hex_fe.Thm_GlobalTheory_AdelicU_normInf_eq_opNorm
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_AdelicU_opNorm_mul_le
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_ThKAdmAut_dOp_nonneg
import Theorems.hex_11.hex_1d.Thm_GlobalTheory_ThKAdmAut_opNorm_le_exp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinSmooth
open Formalism.MainNotions.S (AutInst uMat)
open GlobalTheory.ThKAdmAut (opNorm_le_exp dOp_nonneg)
namespace GlobalTheory.HCFinSmooth
theorem _root_.solution (I : AutInst) (x : I.Ginf) (v : InfinitePlace I.F) :
    (normInf I.F v (matHom _ I.cm.sig I.J (projArch I.cm.sig I.J v (GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (x, 1)))).1 : ℝ) ≤
      max 1 ((opNorm (I.P v) : ℝ) * opNorm (I.P v)⁻¹) * Real.exp (GlobalTheory.Count.dOp (uMat (x v))) := by
  rw [normInf_eq_opNorm (isCMExt_inst I) (tauOf I v)]
  have h1 := archMat_bridge I (x, 1) v
  rw [GlobalTheory.Orb.archMat_apply] at h1
  rw [h1]
  have h2 : (opNorm (I.P v * uMat (x v) * (I.P v)⁻¹) : ℝ) ≤ opNorm (I.P v) * opNorm (uMat (x v)) * opNorm (I.P v)⁻¹ := by
    exact_mod_cast (opNorm_mul_le _ _).trans (mul_le_mul' (opNorm_mul_le _ _) le_rfl)
  refine h2.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul (le_max_right _ _) (opNorm_le_exp _) (NNReal.coe_nonneg _) (by positivity)
end GlobalTheory.HCFinSmooth
