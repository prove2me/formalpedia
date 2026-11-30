-- Prove2me | Theorems.hex_0b.hex_7d.Thm_GlobalTheory_Sl2Ad_form_apply
-- name    : GlobalTheory.Sl2Ad.form_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:25:14.404805+00:00
-- url     : https://prove2.me/theorems/0b7d9ebb-9e07-4fa4-b31a-58c931f45fe5
-- title:
--   Sl2 Ad: form apply
-- statement:
--   The Sl2 Ad construction uses the form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordConjOfCoord.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordConjOfCoord.lean#L85-L87

import Mathlib
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.Sl2Ad
variable {K : Type*} [Field K]

theorem GlobalTheory.Sl2Ad.form_apply (v w : Fin 3 → K) : form v w = v 0 * w 1 + v 1 * w 0 + 2 * (v 2 * w 2) := by sorry
