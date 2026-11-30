-- Prove2me | Theorems.hex_0f.hex_1b.Thm_UpperTheory_KStar_Words_pow_val_add
-- name    : UpperTheory.KStar.Words.pow_val_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:32:30.561107+00:00
-- url     : https://prove2.me/theorems/0f1b6169-ed10-46b3-8368-1c2e2723c6b8
-- title:
--   Words: pow val add
-- statement:
--   The Words construction uses the pow val add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/PlaceOfLetterInjective.lean#L66-L69

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Words
open Formalism.HC Formalism.FrobeniusOrbits
variable {φ : Frame}

theorem UpperTheory.KStar.Words.pow_val_add (g : φ.GG) (i : ZMod (orderOf g)) (k : ℕ) :
    g ^ (i + (k : ZMod (orderOf g))).val = g ^ (i.val + k) := by sorry
