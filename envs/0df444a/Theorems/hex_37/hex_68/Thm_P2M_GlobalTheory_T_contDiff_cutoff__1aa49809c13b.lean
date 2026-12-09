-- Prove2me | Theorems.hex_37.hex_68.Thm_P2M_GlobalTheory_T_contDiff_cutoff__1aa49809c13b
-- name    : P2M_GlobalTheory_T_contDiff_cutoff__1aa49809c13b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:29:11.110557+00:00
-- url     : https://prove2.me/theorems/3768ce19-cdaf-565c-bd5b-29fb02888752
-- title:
--   P2 M Global Theory T cont Diff cutoff  1aa49809c13b: P2 M Global Theory T cont Diff cutoff  1aa49809c13b
-- statement:
--   The P2 M Global Theory T cont Diff cutoff  1aa49809c13b construction uses the P2 M Global Theory T cont Diff cutoff  1aa49809c13b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffCutoffStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffCutoffStatement.lean#L8-L9

import Mathlib
import Definitions.hex_75.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffCutoff
import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_47.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffCutoffStatement
import Theorems.hex_2c.hex_07.Thm_ReciprocityTheory_L2DbarEstimates_F_cutoff
import Theorems.hex_ee.hex_f7.Thm_ReciprocityTheory_L2DbarEstimates_I_cutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_contDiff_cutoff__1aa49809c13b : ContDiff ℝ ∞ GlobalTheory.ChernReg.cutoff := by sorry

alias «GlobalTheory».«T».«contDiff_cutoff'» := P2M_GlobalTheory_T_contDiff_cutoff__1aa49809c13b
