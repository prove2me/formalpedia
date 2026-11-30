-- Prove2me | Theorems.hex_0a.hex_f6.Thm_GlobalTheory_T_dominance_of_weyl_character_coeff
-- name    : GlobalTheory.T.dominance_of_weyl_character_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:08:21.616054+00:00
-- url     : https://prove2.me/theorems/0af604b8-6161-5937-81b0-f7adb9b1c8a5
-- title:
--   T: dominance of weyl character coeff
-- statement:
--   The T construction uses the dominance of weyl character coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeffStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominanceOfWeylCharacterCoeffStatement.lean#L10-L12

import Mathlib
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_c5.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dominance_of_weyl_character_coeff : ∀ {n : ℕ} (lam : Fin n → ℤ), Antitone lam → ∀ p : LP n, p * altL (delZ n) ^ 2 = pPL n * altL (lam + delZ n) ^ 2 →
    ∀ μ, p.coeff μ ≠ 0 → DomLE (wtR μ) (m0 lam) := by sorry
