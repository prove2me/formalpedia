-- Prove2me | Theorems.hex_2f.hex_2f.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_lam_add
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.lam_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:46.118173+00:00
-- url     : https://prove2.me/theorems/2f2fe132-0211-580a-88e6-fccaf4bc81dc
-- title:
--   Lemma H: lam add
-- statement:
--   The Lemma H construction uses the lam add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L301-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L301-L312

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.lam_add (lam : Fin n → ℤ) (hl : StrictAnti lam) :
    ∀ (d i : ℕ) (h : i + d < n), lam ⟨i + d, h⟩ + d ≤ lam ⟨i, by omega⟩ := by sorry
