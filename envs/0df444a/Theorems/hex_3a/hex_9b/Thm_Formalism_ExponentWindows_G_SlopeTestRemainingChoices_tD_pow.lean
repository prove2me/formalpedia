-- Prove2me | Theorems.hex_3a.hex_9b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_pow
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:26:35.892995+00:00
-- url     : https://prove2.me/theorems/3a9b20c6-6c7e-4b3a-b0ee-b22030ca99a6
-- title:
--   Slope Test Remaining Choices: t D pow
-- statement:
--   The Slope Test Remaining Choices construction uses the t D pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L158-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L158-L171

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_pow (σ : Ks ≃ₐ[LL] Ks) (N : ℕ) (h : ∀ x : Ks, (⇑σ)^[N] x = x) : tD D σ ^ N = 1 := by sorry
