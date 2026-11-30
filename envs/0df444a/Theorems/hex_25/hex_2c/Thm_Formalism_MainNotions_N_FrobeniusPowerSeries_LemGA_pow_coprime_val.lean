-- Prove2me | Theorems.hex_25.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LemGA_pow_coprime_val
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_coprime_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:24:30.587481+00:00
-- url     : https://prove2.me/theorems/252c585c-c25d-4365-b0e6-f68e81ff8a30
-- title:
--   Lem GA: pow coprime val
-- statement:
--   The Lem GA construction uses the pow coprime val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L63-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/LeValOneAddPowSub.lean#L63-L75

import Mathlib
import Definitions.hex_a6.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LeValOneAddPowSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA
variable {LL : Type*} [Field LL] (v : AddValuation LL (WithTop ℚ))

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.LemGA.pow_coprime_val (l : ℕ) (hvl : v (l : LL) = 1) {y : LL} {a : WithTop ℚ} (ha : 0 < a)
    (h : v (y - 1) = a) (n : ℕ) (hn : Nat.Coprime n l) : v (y ^ n - 1) = a := by sorry
