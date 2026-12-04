-- Prove2me | Theorems.hex_12.hex_ee.Thm_GlobalTheory_HCChar_weylOrder_ne_zero
-- name    : GlobalTheory.HCChar.weylOrder_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:04:25.404947+00:00
-- url     : https://prove2.me/theorems/12ee93af-fe35-5ca1-9a33-327735ca1b3d
-- title:
--   HCChar: weyl Order ne zero
-- statement:
--   The HCChar construction uses the weyl Order ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L60-L85

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_ca.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylGroupOrderNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial GlobalTheory.Orb GlobalTheory.HCChar
open Formalism.REAL (UJ)
open GlobalTheory GlobalTheory.HCChar

theorem GlobalTheory.HCChar.weylOrder_ne_zero : ∀ (n : ℕ) (ε : Fin n → Bool) (T : Subgroup (UJ ε)), IsCartanSub T → weylOrder T ≠ 0 := by sorry
