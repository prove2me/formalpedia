-- Prove2me | Theorems.hex_09.hex_a2.Thm_GlobalTheory_SmoothStabilizerQuotient_exists_maximal
-- name    : GlobalTheory.SmoothStabilizerQuotient.exists_maximal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:00:06.042043+00:00
-- url     : https://prove2.me/theorems/09a277e1-3c5a-58f7-820b-91a1c5b5f75c
-- title:
--   Smooth Stabilizer Quotient: exists maximal
-- statement:
--   The Smooth Stabilizer Quotient construction uses the exists maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIrreducibleSubquotient.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIrreducibleSubquotient.lean#L24-L48

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_5c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleSubquotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothStabilizerQuotient
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SmoothStabilizerQuotient.exists_maximal (π : Representation ℂ G V) {v : V} (hv : v ≠ 0) :
    ∃ T : Subrepresentation π, Maximal (fun U : Subrepresentation π => v ∉ U.toSubmodule) T := by sorry
