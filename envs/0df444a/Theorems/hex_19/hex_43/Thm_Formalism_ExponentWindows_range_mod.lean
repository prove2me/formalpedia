-- Prove2me | Theorems.hex_19.hex_43.Thm_Formalism_ExponentWindows_range_mod
-- name    : Formalism.ExponentWindows.range_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:21:46.494013+00:00
-- url     : https://prove2.me/theorems/1943be7b-f222-5a37-a62c-abb0357de72c
-- title:
--   Exponent Windows: range mod
-- statement:
--   The Exponent Windows construction uses the range mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L192-L196

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ}

theorem Formalism.ExponentWindows.range_mod (x : ℕ → ℕ) (hmono : StrictMono x) (hx0 : x 0 = 0) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (y : ℕ) :
    (∃ m, x m = y) ↔ ∃ m, x m = y % n := by sorry
