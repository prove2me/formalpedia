-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgBaseCnt.limit_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:37:57.723591+00:00
-- url     : https://prove2.me/submissions/db1729fa-7810-43f7-a67a-5227b7697a14

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_29.hex_0d.Thm_GlobalTheory_CompanionTheory_SW_UnitProdAlg_mul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_e3.hex_2c.Thm_GroundTheory_Automorphic_SqNorm_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_f1.hex_54.Thm_PI_VolStabS_HasDens_const_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgBaseCnt
namespace GlobalTheory.CompanionTheory.RgBaseCnt
theorem _root_.solution {κ : ℝ≥0} {pc vol V L : ℝ≥0∞} {P a b : ℝ → ℝ≥0∞}
    (h0 : pc ≠ 0) (h1 : pc ≠ ⊤) (hv0 : vol ≠ 0) (hvt : vol ≠ ⊤) (hV0 : V ≠ 0) (hVt : V ≠ ⊤)
    (hP : Tendsto P (𝓝[>] 1) (𝓝 (L * pc)))
    (hLt : L ≠ ⊤)
    (hA : Tendsto (fun s : ℝ => ENNReal.ofReal (s - 1) * ((κ : ℝ≥0∞) * a s)) (𝓝[>] 1) (𝓝 (vol * V / 2)))
    (hB : Tendsto (fun s : ℝ => ENNReal.ofReal (s - 1) * b s) (𝓝[>] 1) (𝓝 (pc * vol * V)))
    (hR : ∀ s : ℝ, 1 < s → P s * a s = b s) : L / 2 = κ := by
  have hW0 : vol * V ≠ 0 := mul_ne_zero hv0 hV0
  have hWt : vol * V ≠ ⊤ := ENNReal.mul_ne_top hvt hVt
  have hLp : L * pc ≠ ⊤ := ENNReal.mul_ne_top hLt h1
  have hWh : vol * V / 2 ≠ ⊤ := ENNReal.div_ne_top hWt (by norm_num)
  have e1 := ENNReal.Tendsto.mul hP (Or.inr hWh) hA (Or.inr hLp)
  have e2 := ENNReal.Tendsto.const_mul (a := (κ : ℝ≥0∞)) hB (Or.inr ENNReal.coe_ne_top)
  have e3 : (L * pc) * (vol * V / 2) = (κ : ℝ≥0∞) * (pc * vol * V) := by
    refine tendsto_nhds_unique e1 (e2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← hR s hs]
    ring
  have hpw : pc * (vol * V) ≠ 0 := mul_ne_zero h0 hW0
  have hpwt : pc * (vol * V) ≠ ⊤ := ENNReal.mul_ne_top h1 hWt
  have e4 : (L / 2) * (pc * (vol * V)) = (κ : ℝ≥0∞) * (pc * (vol * V)) := by
    rw [mul_assoc pc vol V] at e3
    rw [← e3, div_eq_mul_inv, div_eq_mul_inv]
    ring
  exact (ENNReal.mul_left_inj hpw hpwt).1 e4
end GlobalTheory.CompanionTheory.RgBaseCnt
