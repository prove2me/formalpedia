-- Prove2me | Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:28:41.292817+00:00
-- url     : https://prove2.me/theorems/20991bc0-b913-46a1-b059-c656035ab0aa
-- title:
--   Slope Test Remaining Choices: t D tmul
-- statement:
--   The Slope Test Remaining Choices construction uses the t D tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L13-L13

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
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_tmul (τ : Ks ≃ₐ[LL] Ks) (x : Ks) (d : D) : tD D τ (x ⊗ₜ[LL] d) = τ x ⊗ₜ[LL] d := by sorry
