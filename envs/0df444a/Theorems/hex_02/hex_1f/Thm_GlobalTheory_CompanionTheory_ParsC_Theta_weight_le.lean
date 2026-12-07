-- Prove2me | Theorems.hex_02.hex_1f.Thm_GlobalTheory_CompanionTheory_ParsC_Theta_weight_le
-- name    : GlobalTheory.CompanionTheory.ParsC.Theta.weight_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:52.420487+00:00
-- url     : https://prove2.me/theorems/021f7d90-62ae-55cf-a3a7-850753636a1f
-- title:
--   Theta: weight le
-- statement:
--   The Theta construction uses the weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLeColRight.lean#L46-L56

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeColRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.Theta

theorem GlobalTheory.CompanionTheory.ParsC.Theta.weight_le (κ : M22) (y q : V2) (N i : ℕ) :
    (1 + ‖κ‖) ^ N * (1 + ‖q‖) ^ i * (1 + ‖y‖) ^ 5 ≤ (1 + ‖((col κ y, q) : M23 × V2)‖) ^ (N + i + 5) := by sorry
