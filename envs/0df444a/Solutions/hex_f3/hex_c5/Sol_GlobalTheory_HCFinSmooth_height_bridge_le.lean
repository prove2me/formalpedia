-- Prove2me | solution 1 for GlobalTheory.HCFinSmooth.height_bridge_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:49.49652+00:00
-- url     : https://prove2.me/submissions/7ede4dc4-176d-4c62-b0fb-391eb58d08e1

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
import Theorems.hex_84.hex_8a.Thm_GlobalTheory_HCFinSmooth_mem_infPts_bridge
import Theorems.hex_f1.hex_ec.Thm_GlobalTheory_HCFinSmooth_normInf_bridge_le
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_0e.hex_05.Thm_Formalism_L2_Indef_IndefColsR_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_bb.hex_26.Thm_GlobalTheory_AdelicU_height_eq
import Theorems.hex_76.hex_2f.Thm_GlobalTheory_AdelicU_htFin_one
import Theorems.hex_b0.hex_86.Thm_GlobalTheory_AdelicU_mem_infPts_iff_forall
import Theorems.hex_3e.hex_3c.Thm_GlobalTheory_Count_Cartan_dOp_inv
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_cd.hex_21.Thm_GlobalTheory_RowLev_Red_map_inv
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_86.hex_0d.Thm_GlobalTheory_ThKAdmAut_dOp_nonneg
import Theorems.hex_11.hex_1d.Thm_GlobalTheory_ThKAdmAut_opNorm_le_exp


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
theorem _root_.solution (I : AutInst) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : I.Ginf,
      (height I.cm.sig I.J (GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (y, 1)) : ℝ) ≤ C * Real.exp (GlobalTheory.Dec.dSum I y) := by
  refine ⟨∏ v, max 1 ((opNorm (I.P v) : ℝ) * opNorm (I.P v)⁻¹), by positivity, fun y => ?_⟩
  have hfin : ∀ v, htFin I.F v (matHom _ I.cm.sig I.J (proj I.cm.sig I.J v (GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (y, 1)))) = 1 :=
    fun v => by rw [mem_infPts_iff_forall.1 (mem_infPts_bridge I y) v, map_one, htFin_one]
  rw [height_eq, finprod_eq_one_of_forall_eq_one hfin, mul_one, GlobalTheory.Dec.dSum, Real.exp_sum,
    ← Finset.prod_mul_distrib, NNReal.coe_prod]
  refine Finset.prod_le_prod (fun _ _ => NNReal.coe_nonneg _) fun v _ => ?_
  rw [htInf, htOf, NNReal.coe_max, NNReal.coe_max]
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (dOp_nonneg _)))
    (max_le (normInf_bridge_le I y v) ?_)
  have h3 := normInf_bridge_le I y⁻¹ v
  have h4 : GlobalTheory.Count.dOp (uMat (y⁻¹ v)) = GlobalTheory.Count.dOp (uMat (y v)) := by
    rw [← GlobalTheory.Count.Cartan.dOp_inv (y v).2]
    exact congrArg GlobalTheory.Count.dOp (Matrix.coe_units_inv _)
  have h5 : GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (y⁻¹, 1) = (GlobalTheory.HCFinU.bridgeS I I.cm.sig rfl (y, 1))⁻¹ := by
    rw [← map_inv, Prod.inv_mk, inv_one]
  rw [h4, h5, map_inv, map_inv] at h3
  exact h3
end GlobalTheory.HCFinSmooth
