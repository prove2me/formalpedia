-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.Code.code_failure_power_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:47:51.31598+00:00
-- url     : https://prove2.me/submissions/33b7a315-6ad4-449b-aef4-a3aa22d0346f

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/CodeNumerics.lean:L104-L144
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.Code.code_failure_power_bound. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Definitions.hex_cf.hex_ab.Def_OAI_Combinatorics_BinaryEdit_CodeNumerics

-- ---- from OAI.Combinatorics.BinaryEdit.CodeNumerics ----
namespace OAI

/-! Numerical estimates used in the fixed-length binary conversion. -/

open Filter Asymptotics

namespace TreeEdit.BinaryLower.Code

/-- Elementary failure tail at the source logarithmic segment threshold. -/
theorem code_failure_power_bound {M : ℕ} (hM : 1 ≤ M) :
    (9 / 10 : ℝ) ^ segmentThreshold M * (M : ℝ) ^ 12 ≤ 1 := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hlog0 := Real.log_nonneg hM1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    exact this
  have hlogbase : Real.log (M : ℝ) ≤ Real.logb 2 (M : ℝ) := by
    rw [Real.logb, le_div_iff₀ hlog2pos]
    nlinarith
  have hthreshold : 120 * Real.log (M : ℝ) ≤ (segmentThreshold M : ℝ) := by
    have hceil := Nat.le_ceil (120 * Real.logb 2 (M : ℝ))
    change 120 * Real.logb 2 (M : ℝ) ≤ (segmentThreshold M : ℝ) at hceil
    linarith
  have hbase : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    have := Real.add_one_le_exp (-(1 / 10 : ℝ))
    linarith
  have htail : (9 / 10 : ℝ) ^ segmentThreshold M ≤
      Real.exp (-(12 * Real.log (M : ℝ))) := by
    calc
      (9 / 10 : ℝ) ^ segmentThreshold M ≤
          Real.exp (-(1 / 10 : ℝ)) ^ segmentThreshold M :=
        pow_le_pow_left₀ (by norm_num) hbase _
      _ = Real.exp ((segmentThreshold M : ℝ) * (-(1 / 10 : ℝ))) :=
        (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(12 * Real.log (M : ℝ))) :=
        Real.exp_monotone (by linarith)
  have hexp : Real.exp (-(12 * Real.log (M : ℝ))) = ((M : ℝ) ^ 12)⁻¹ := by
    rw [Real.exp_neg]
    congr 1
    have := Real.exp_nat_mul (Real.log (M : ℝ)) 12
    norm_num only [Nat.cast_ofNat] at this
    rw [this, Real.exp_log hMpos]
  rw [hexp] at htail
  have hmul := mul_le_mul_of_nonneg_right htail
    (show 0 ≤ (M : ℝ) ^ 12 by positivity)
  simpa [ne_of_gt hMpos] using hmul

end TreeEdit.BinaryLower.Code

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.Code
open Filter Asymptotics


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.Code.code_failure_power_bound := @_root_.OAI.TreeEdit.BinaryLower.Code.code_failure_power_bound
