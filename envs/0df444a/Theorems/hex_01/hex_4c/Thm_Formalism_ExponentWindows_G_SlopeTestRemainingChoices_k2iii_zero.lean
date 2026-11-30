-- Prove2me | Theorems.hex_01.hex_4c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_zero
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.k2iii_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:29:59.392128+00:00
-- url     : https://prove2.me/theorems/014cb942-12c1-4ccb-9785-d8e5aea641f5
-- title:
--   Slope Test Remaining Choices: k2iii zero
-- statement:
--   The Slope Test Remaining Choices construction uses the k2iii zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L551-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L551-L563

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.k2iii_zero (Lev : Level LL Ks Δ) (ℓ s : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s)
    (X' : Submodule LL D) (v : Ks ⊗[LL] D) (hτ : ∀ j, tD D (Lev.τ j) v - v ∈ X'.baseChange Ks)
    (h : tD D Lev.σ v - v ∈ X'.baseChange Ks) :
    ∃ d : D, v - (1 : Ks) ⊗ₜ[LL] d ∈ X'.baseChange Ks := by sorry
