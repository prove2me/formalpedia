-- Prove2me | solution 1 for GlobalTheory.T.exists_isDiamondMatrixGamma1Gamma0_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:44.545987+00:00
-- url     : https://prove2.me/submissions/1eb3397b-da38-4ae8-8557-fd7647c56fd2

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprime
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprimeStatement
import Theorems.hex_d0.hex_bd.Thm_GlobalTheory_diam_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l d : ℕ), 0 < N → Nat.Coprime N l → Nat.Coprime d N → ∃ γ : SL(2, ℤ), IsDiam N l d γ := by
  first | exact @GlobalTheory.diam_exists | exact GlobalTheory.diam_exists | (intros; apply GlobalTheory.diam_exists <;> assumption)
end _root_.GlobalTheory.T
