-- Prove2me | Theorems.hex_47.hex_c3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_prod_one
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_prod_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:29:50.950546+00:00
-- url     : https://prove2.me/theorems/47c36810-b0f2-4a45-b040-e7a070d2fd5e
-- title:
--   Slope Test Remaining Choices: aeval prod one
-- statement:
--   The Slope Test Remaining Choices construction uses the aeval prod one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L254-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L254-L264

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_prod_one (T : Module.End LL W) (N : ℕ) (hT : T ^ N = 1) (s : Finset ℤ) (c : ℤ → LL) :
    Polynomial.aeval T (∏ i ∈ s, ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c i))) =
      algebraMap LL (Module.End LL W) (∏ i ∈ s, (1 - c i)) := by sorry
