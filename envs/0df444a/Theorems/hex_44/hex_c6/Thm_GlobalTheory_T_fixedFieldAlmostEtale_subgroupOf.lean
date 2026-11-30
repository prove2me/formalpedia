-- Prove2me | Theorems.hex_44.hex_c6.Thm_GlobalTheory_T_fixedFieldAlmostEtale_subgroupOf
-- name    : GlobalTheory.T.fixedFieldAlmostEtale_subgroupOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:23:13.86426+00:00
-- url     : https://prove2.me/theorems/44c60c08-5170-51e5-b72b-d94ded4ef35b
-- title:
--   T: fixed Field Almost Etale subgroup Of
-- statement:
--   The T construction uses the fixed Field Almost Etale subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleSubgroupOfStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleSubgroupOfStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleSubgroupOf
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_2b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleSubgroupOfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fixedFieldAlmostEtale_subgroupOf : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] (U H : Subgroup G), AlmostSep v U → AlmostSep v (U.subgroupOf H) := by sorry
