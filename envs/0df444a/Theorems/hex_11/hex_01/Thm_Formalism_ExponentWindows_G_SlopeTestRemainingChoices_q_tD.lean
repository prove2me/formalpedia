-- Prove2me | Theorems.hex_11.hex_01.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_q_tD
-- name    : Formalism.ExponentWindows.G.SlopeTestRemainingChoices.q_tD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T22:26:47.23395+00:00
-- url     : https://prove2.me/theorems/1101861b-e54c-454a-a2f0-be1b1306a8ad
-- title:
--   Slope Test Remaining Choices: q t D
-- statement:
--   The Slope Test Remaining Choices construction uses the q t D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L90-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Graded.lean#L90-L95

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

theorem Formalism.ExponentWindows.G.SlopeTestRemainingChoices.q_tD (X : Submodule LL D) (τ : Ks ≃ₐ[LL] Ks) (v : Ks ⊗[LL] D) :
    (X.mkQ).lTensor Ks (tD D τ v) = tD (D ⧸ X) τ ((X.mkQ).lTensor Ks v) := by sorry
