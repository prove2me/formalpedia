-- Prove2me | Theorems.hex_0f.hex_94.Thm_UpperTheory_V_K_numT
-- name    : UpperTheory.V.K.numT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:09.022308+00:00
-- url     : https://prove2.me/theorems/0f946f13-a6de-5b28-8241-339bc4f78a0a
-- title:
--   K: num T
-- statement:
--   The K construction uses the num T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumT.lean#L5-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/NumT.lean#L5-L55

import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V UpperTheory.V.K

theorem UpperTheory.V.K.numT :
    ∀ C : ℝ, ∃ C' : ℝ, ∀ e n D : ℕ, 1 ≤ e → 1 ≤ n → 1 ≤ D → tBound C (2 * e) (4 * e + 4) n D ≤ kBound C' e n D := by sorry
