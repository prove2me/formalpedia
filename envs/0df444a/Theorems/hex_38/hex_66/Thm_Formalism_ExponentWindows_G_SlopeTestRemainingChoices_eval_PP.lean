-- Prove2me | Theorems.hex_38.hex_66.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_eval_PP
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eval_PP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:30:01.657208+00:00
-- url     : https://prove2.me/theorems/38663478-1ca6-4f00-b4b1-7becd8ad16fc
-- title:
--   Slope Test Remaining Choices: eval PP
-- statement:
--   The Slope Test Remaining Choices construction uses the eval PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L247-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L247-L252

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eval_PP (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ) :
    (PPoly u ℓ E JS).eval 1 =
      (∏ i ∈ JS.erase 0, (1 - ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) * ((ℓ ^ E : ℕ) : LL) := by sorry
