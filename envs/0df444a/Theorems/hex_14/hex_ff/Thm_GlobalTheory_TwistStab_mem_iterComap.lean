-- Prove2me | Theorems.hex_14.hex_ff.Thm_GlobalTheory_TwistStab_mem_iterComap
-- name    : GlobalTheory.TwistStab.mem_iterComap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:44.884822+00:00
-- url     : https://prove2.me/theorems/14ff59f2-d963-58ba-801b-370fed25447c
-- title:
--   Twist Stab: mem iter Comap
-- statement:
--   The Twist Stab construction uses the mem iter Comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormFixedDecomposition.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormFixedDecomposition.lean#L40-L44

import Mathlib
import Definitions.hex_13.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormFixedDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.TwistStab
variable {H : Type} [Group H]

theorem GlobalTheory.TwistStab.mem_iterComap (T : H →* H) (K : Subgroup H) :
    ∀ (n : ℕ) (x : H), x ∈ iterComap T K n ↔ (⇑T)^[n] x ∈ K
  := by sorry
