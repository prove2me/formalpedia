-- Prove2me | Theorems.hex_23.hex_02.Thm_GlobalTheory_CompanionTheory_CliffModel_star_coefA
-- name    : GlobalTheory.CompanionTheory.CliffModel.star_coefA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:11:48.144127+00:00
-- url     : https://prove2.me/theorems/2302defa-875d-55ab-939b-b578a0b4f2b2
-- title:
--   Cliff Model: star coef A
-- statement:
--   The Cliff Model construction uses the star coef A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L200-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean#L200-L205

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_4d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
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
open scoped InnerProductSpace Kronecker
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffModel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.CliffModel.star_coefA {n : ℕ} {s : ℂ} (hs : star s = s) (a b : Fin n) :
    star (coefA s a b) = coefC s b a := by sorry
