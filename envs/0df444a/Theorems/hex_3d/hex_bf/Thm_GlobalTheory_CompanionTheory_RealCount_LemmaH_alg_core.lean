-- Prove2me | Theorems.hex_3d.hex_bf.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_alg_core
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.alg_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:38.202578+00:00
-- url     : https://prove2.me/theorems/3dbf7025-ef2c-5ce4-b53e-cec31bf34f2a
-- title:
--   Lemma H: alg core
-- statement:
--   The Lemma H construction uses the alg core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L31-L44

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

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.alg_core (R U c0 Pa SA SB Ls L1 L2 G1 GA : ℝ) (hR : 0 < R) (hU : 0 < U)
    (h1 : SA ≤ R * c0) (h2 : U * (c0 - (R + U - 1)) ≤ SB) (h3 : Pa + SA + SB ≤ Ls + L1 + L2)
    (h4 : Pa ≤ Ls) (hE : GA ≤ G1 + R * U) (hC : R * L2 + 2 * R * U * (R + U) ≤ U * L1) :
    Pa + SA + GA ≤ Ls + L1 + G1 := by sorry
