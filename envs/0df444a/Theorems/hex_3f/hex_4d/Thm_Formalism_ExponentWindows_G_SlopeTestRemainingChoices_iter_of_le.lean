-- Prove2me | Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.iter_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:33:27.327931+00:00
-- url     : https://prove2.me/theorems/3f4de295-dc60-4062-8b8f-683b33006a30
-- title:
--   Slope Test Remaining Choices: iter of le
-- statement:
--   The Slope Test Remaining Choices construction uses the iter of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L403-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L403-L408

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
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.iter_of_le (σ : Ks ≃ₐ[LL] Ks) (ℓ s E : ℕ) (h : ∀ x : Ks, (⇑σ)^[ℓ ^ s] x = x) (hE : s ≤ E)
    (x : Ks) : (⇑σ)^[ℓ ^ E] x = x := by sorry
