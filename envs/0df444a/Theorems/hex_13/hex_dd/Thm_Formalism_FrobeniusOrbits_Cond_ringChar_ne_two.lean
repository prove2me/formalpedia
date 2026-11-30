-- Prove2me | Theorems.hex_13.hex_dd.Thm_Formalism_FrobeniusOrbits_Cond_ringChar_ne_two
-- name    : Formalism.FrobeniusOrbits.Cond.ringChar_ne_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T14:10:50.158176+00:00
-- url     : https://prove2.me/theorems/13ddb41f-2e66-4b57-820f-be80593e6159
-- title:
--   Cond: ring Char ne two
-- statement:
--   The Cond construction uses the ring Char ne two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/EqZeroOfNegEq.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/EqZeroOfNegEq.lean#L25-L28

import Mathlib
import Definitions.hex_b3.hex_f6.Def_Formalism_FrobeniusOrbits_HostThickExists
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a8.hex_35.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_EqZeroOfNegEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Polynomial
noncomputable section
open Formalism Formalism.FrobeniusOrbits
open Formalism.TwoAdicCyclotomicDecomposition
open Formalism.FrobeniusOrbits.Cond
variable {K : Type*} [Field K] [CharZero K]

theorem Formalism.FrobeniusOrbits.Cond.ringChar_ne_two {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) : ringChar (ZMod p) ≠ 2 := by sorry
