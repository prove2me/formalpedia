-- Prove2me | Theorems.hex_3c.hex_5c.Thm_GlobalTheory_CompanionTheory_RealCountG_wtR_injective
-- name    : GlobalTheory.CompanionTheory.RealCountG.wtR_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:03:26.70913+00:00
-- url     : https://prove2.me/theorems/3c5cdef2-96f0-53ca-ad24-3bd7e40a01a4
-- title:
--   Real Count G: wt R injective
-- statement:
--   The Real Count G construction uses the wt R injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WtRInjective.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WtRInjective.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.RealCountG.wtR_injective : Function.Injective (wtR : (Fin n → ℤ) → Fin n → ℝ) := by sorry
