-- Prove2me | Theorems.hex_0f.hex_13.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fixed_all
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:27:04.027806+00:00
-- url     : https://prove2.me/theorems/0f1346ed-0462-4847-918e-134c31b65803
-- title:
--   Slope Test Remaining Choices: fixed all
-- statement:
--   The Slope Test Remaining Choices construction uses the fixed all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L541-L549
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L541-L549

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_all (Lev : Level LL Ks Δ) (ℓ s : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) {W : Type} [AddCommGroup W]
    [Module LL W] (y : Ks ⊗[LL] W) (hσ : tD W Lev.σ y = y) (hτ : ∀ j, tD W (Lev.τ j) y = y) :
    ∃ w : W, y = (1 : Ks) ⊗ₜ[LL] w := by sorry
