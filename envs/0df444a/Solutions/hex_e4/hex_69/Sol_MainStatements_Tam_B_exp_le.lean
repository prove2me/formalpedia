-- Prove2me | solution 1 for MainStatements.Tam.B.exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:24.929553+00:00
-- url     : https://prove2.me/submissions/eccacbc1-7ae3-409b-a59d-3980a8c0ee7c

import Definitions.hex_a6.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_LowSt
import Definitions.hex_1e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMeasureFinitePartPreimage
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRealComponentHomUnitaryAdelic
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_b0.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_BoxExistence_ExistsBox
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_95.hex_0f.Thm_GlobalTheory_IsAnalyticGroupChart_exp_log
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_log
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.B
namespace MainStatements.Tam.B
theorem _root_.solution (f r : ℕ) (dd : ℝ) (hf : 1 ≤ f) (hr : 2 ≤ r) (hd : 1 ≤ dd) :
    Real.exp (-(3 * ((f : ℝ) * (r : ℝ) ^ 2 * (Real.log ((f : ℝ) * r + 3) + 1) + Real.log dd))) ≤
      (((r : ℝ) ^ (r ^ 2))⁻¹) ^ f * ((3 : ℝ) ^ (2 * f * r ^ 2))⁻¹ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hpos : 0 < (((r : ℝ) ^ (r ^ 2))⁻¹) ^ f * ((3 : ℝ) ^ (2 * f * r ^ 2))⁻¹ := by positivity
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_inv, Real.log_pow, Real.log_inv,
    Real.log_pow]
  push_cast
  have hf0 : (0 : ℝ) ≤ f := by positivity
  have hfr : (0 : ℝ) ≤ (f : ℝ) * (r : ℝ) ^ 2 := by positivity
  have h1 : Real.log r ≤ Real.log ((f : ℝ) * r + 3) := by
    apply Real.log_le_log hr0
    have : (1 : ℝ) ≤ f := by exact_mod_cast hf
    nlinarith
  have h3 : Real.log 3 ≤ Real.log ((f : ℝ) * r + 3) := by
    apply Real.log_le_log (by norm_num)
    have : (0 : ℝ) ≤ (f : ℝ) * r := by positivity
    linarith
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hd0 : 0 ≤ Real.log dd := Real.log_nonneg hd
  have e1 : (f : ℝ) * ((r : ℝ) ^ 2 * Real.log r) ≤ (f : ℝ) * (r : ℝ) ^ 2 * Real.log ((f : ℝ) * r + 3) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hfr
  have e2 : 2 * (f : ℝ) * (r : ℝ) ^ 2 * Real.log 3 ≤ 2 * ((f : ℝ) * (r : ℝ) ^ 2 * Real.log ((f : ℝ) * r + 3)) := by
    have := mul_le_mul_of_nonneg_left h3 hfr
    linarith
  nlinarith
end MainStatements.Tam.B
