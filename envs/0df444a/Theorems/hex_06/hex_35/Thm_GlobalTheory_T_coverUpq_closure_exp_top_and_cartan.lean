-- Prove2me | Theorems.hex_06.hex_35.Thm_GlobalTheory_T_coverUpq_closure_exp_top_and_cartan
-- name    : GlobalTheory.T.coverUpq_closure_exp_top_and_cartan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:34:17.614142+00:00
-- url     : https://prove2.me/theorems/06358bca-b10b-57d6-ba97-02ce04ee8a35
-- title:
--   T: cover Upq closure exp top and cartan
-- statement:
--   The T construction uses the cover Upq closure exp top and cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartan
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coverUpq_closure_exp_top_and_cartan : ∀ (p q : ℕ), 1 ≤ p + q → ∀ T : GrpData p q, Subgroup.closure (T.expt '' upq p q) = ⊤ ∧ ∀ g : T.G, ∃ k ∈ T.Kset, ∃ Y ∈ pR p q, g = k * T.expt Y := by sorry
