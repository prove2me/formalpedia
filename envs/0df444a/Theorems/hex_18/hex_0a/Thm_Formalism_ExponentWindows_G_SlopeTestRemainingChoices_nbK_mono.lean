-- Prove2me | Theorems.hex_18.hex_0a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_mono
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.nbK_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:29:03.470915+00:00
-- url     : https://prove2.me/theorems/180a2183-a772-4f80-999f-ba38b60ee966
-- title:
--   Slope Test Remaining Choices: nb K mono
-- statement:
--   The Slope Test Remaining Choices construction uses the nb K mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L667-L670
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L667-L670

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
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.nbK_mono (kind : Kind) (b : ℤ) (hb : 0 ≤ b) (U : Submodule LL D) : Monotone (NbK kind b U) := by sorry
