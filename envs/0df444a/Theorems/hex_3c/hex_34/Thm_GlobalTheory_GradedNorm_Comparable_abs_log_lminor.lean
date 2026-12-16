-- Prove2me | Theorems.hex_3c.hex_34.Thm_GlobalTheory_GradedNorm_Comparable_abs_log_lminor
-- name    : GlobalTheory.GradedNorm.Comparable.abs_log_lminor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:23:30.030837+00:00
-- url     : https://prove2.me/theorems/3c34f1f6-e557-525f-ae19-3276f7da39c5
-- title:
--   Comparable: abs log lminor
-- statement:
--   The Comparable construction uses the abs log lminor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L23-L40

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GradedNorm GlobalTheory.GradedNorm.Comparable
open Matrix ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.GradedNorm.Comparable.abs_log_lminor {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {m : ℝ} (hm : 1 ≤ m) (hA : A.PosDef) (hB : B.PosDef)
    (h1 : (((m : ℂ) • B) - A).PosSemidef) (h2 : (((m : ℂ) • A) - B).PosSemidef) (k : Fin (n + 1)) :
    |Real.log (lminor A k).re - Real.log (lminor B k).re| ≤ k * Real.log m := by sorry
