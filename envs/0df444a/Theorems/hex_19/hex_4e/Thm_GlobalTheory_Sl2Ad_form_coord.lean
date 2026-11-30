-- Prove2me | Theorems.hex_19.hex_4e.Thm_GlobalTheory_Sl2Ad_form_coord
-- name    : GlobalTheory.Sl2Ad.form_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:14:23.564482+00:00
-- url     : https://prove2.me/theorems/194e64fc-ba9d-4320-9c98-c49fcb7c552a
-- title:
--   Sl2 Ad: form coord
-- statement:
--   The Sl2 Ad construction uses the form coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordConjOfCoord.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordConjOfCoord.lean#L89-L94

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

theorem GlobalTheory.Sl2Ad.form_coord {X Y : Matrix (Fin 2) (Fin 2) K} (hX : X.trace = 0) (hY : Y.trace = 0) :
    form (coord X) (coord Y) = (X * Y).trace := by sorry
