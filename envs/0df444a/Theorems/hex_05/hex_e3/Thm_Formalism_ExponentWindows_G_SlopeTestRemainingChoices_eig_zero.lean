-- Prove2me | Theorems.hex_05.hex_e3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_eig_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eig_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:30:11.643813+00:00
-- url     : https://prove2.me/theorems/05e37e32-665e-4344-b91d-d2bc8c65969d
-- title:
--   Slope Test Remaining Choices: eig zero
-- statement:
--   The Slope Test Remaining Choices construction uses the eig zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L193-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L193-L214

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.eig_zero (T : Module.End LL W) (N : ℕ) (c : LL) (hT : T ^ N = 1) (hc : c ^ N ≠ 1) (y : W)
    (hy : c • T y = y) : y = 0 := by sorry
