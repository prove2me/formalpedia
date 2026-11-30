-- Prove2me | Theorems.hex_06.hex_b3.Thm_GlobalTheory_CoverExp_closure_expt_eq_top_and_cartan
-- name    : GlobalTheory.CoverExp.closure_expt_eq_top_and_cartan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:28:20.007054+00:00
-- url     : https://prove2.me/theorems/06b368d7-7fab-570c-906a-76d544ea51fa
-- title:
--   Cover Exp: closure expt eq top and cartan
-- statement:
--   The Cover Exp construction uses the closure expt eq top and cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartan.lean#L122-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverUpqClosureExpTopAndCartan.lean#L122-L154

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_7e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.RealPar Matrix
open GlobalTheory GlobalTheory.CoverExp
variable {p q : ℕ}

theorem GlobalTheory.CoverExp.closure_expt_eq_top_and_cartan : ∀ (p q : ℕ), 1 ≤ p + q → ∀ T : GrpData p q,
    Subgroup.closure (T.expt '' upq p q) = ⊤ ∧ ∀ g : T.G, ∃ k ∈ T.Kset, ∃ Y ∈ pR p q, g = k * T.expt Y := by sorry
