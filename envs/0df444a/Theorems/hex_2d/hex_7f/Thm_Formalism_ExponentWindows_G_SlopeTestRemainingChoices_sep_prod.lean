-- Prove2me | Theorems.hex_2d.hex_7f.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_sep_prod
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sep_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:32:15.698974+00:00
-- url     : https://prove2.me/theorems/2d7f2ee6-9f83-4dff-bbcd-a6d5f3a9ca65
-- title:
--   Slope Test Remaining Choices: sep prod
-- statement:
--   The Slope Test Remaining Choices construction uses the sep prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L876-L890
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L876-L890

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
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sep_prod (N : ℕ) (hN : (N : LL) ≠ 0) (I : Finset ℤ) (c : ℤ → LL) (h0 : ∀ i ∈ I, c i ≠ 0)
    (hinj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i ≠ c j) :
    (∏ j ∈ I, ((Polynomial.X : Polynomial LL) ^ N - Polynomial.C (c j))).Separable := by sorry
