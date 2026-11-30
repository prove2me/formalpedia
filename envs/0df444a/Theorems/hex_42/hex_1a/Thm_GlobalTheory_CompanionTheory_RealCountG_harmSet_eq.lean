-- Prove2me | Theorems.hex_42.hex_1a.Thm_GlobalTheory_CompanionTheory_RealCountG_harmSet_eq
-- name    : GlobalTheory.CompanionTheory.RealCountG.harmSet_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:31:47.200634+00:00
-- url     : https://prove2.me/theorems/421ad784-62d0-4b30-8268-a994655168a9
-- title:
--   Real Count G: harm Set eq
-- statement:
--   The Real Count G construction uses the harm Set eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WtRInjective.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WtRInjective.lean#L36-L40

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}
open Classical

theorem GlobalTheory.CompanionTheory.RealCountG.harmSet_eq (lam : Fin n → ℤ) : harmSet lam = (harmZ lam).image wtR := by sorry
