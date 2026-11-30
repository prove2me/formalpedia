-- Prove2me | Theorems.hex_06.hex_77.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.nbK_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:27:21.501814+00:00
-- url     : https://prove2.me/theorems/0677e426-d638-5d1c-a3cd-7f5750160c06
-- title:
--   Slope Test Remaining Choices: nb K zero
-- statement:
--   The Slope Test Remaining Choices construction uses the nb K zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L678-L681
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L678-L681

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.nbK_zero (kind : Kind) (g b : ℤ) (hg : 0 ≤ g) (hb : kind ≠ Kind.thin → g < b)
    (U : Submodule LL D) : NbK kind b U (0 + g) = NbK kind b U 0 := by sorry
