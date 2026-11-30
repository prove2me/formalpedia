-- Prove2me | Theorems.hex_1f.hex_99.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_range_of
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.sum_range_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:01:22.401131+00:00
-- url     : https://prove2.me/theorems/1f998225-0895-59f8-8093-36d0719b5b5f
-- title:
--   Lemma H: sum range of
-- statement:
--   The Lemma H construction uses the sum range of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L295-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L295-L299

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

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.sum_range_of (f : Fin n → ℝ) (G : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (hG : ∀ a : Fin n, G a = f a) :
    ∑ i ∈ Finset.range k, G i = ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), f a := by sorry
