-- Prove2me | Theorems.hex_26.hex_90.Thm_GlobalTheory_FieldPair_Dominates_refl
-- name    : GlobalTheory.FieldPair.Dominates.refl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:05.046348+00:00
-- url     : https://prove2.me/theorems/2690abc3-d30a-5969-a168-0ab676e53621
-- title:
--   Dominates: refl
-- statement:
--   The Dominates construction uses the refl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotDominatesTopPlace.lean#L90-L91

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]

theorem GlobalTheory.FieldPair.Dominates.refl (R : Subring K) : Dominates (RingHom.id K) R R := by sorry
