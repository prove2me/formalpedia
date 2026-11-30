-- Prove2me | Theorems.hex_43.hex_ec.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cst_add
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cst_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:29:44.407834+00:00
-- url     : https://prove2.me/theorems/43ecc8f6-acea-4d2e-bec8-b035c01310a6
-- title:
--   Slope Test Remaining Choices: cst add
-- statement:
--   The Slope Test Remaining Choices construction uses the cst add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L470-L477
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L470-L477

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cst_add (d d' : D) : cstD Ks (d + d') = cstD (LL := LL) Ks d + cstD Ks d' := by sorry
