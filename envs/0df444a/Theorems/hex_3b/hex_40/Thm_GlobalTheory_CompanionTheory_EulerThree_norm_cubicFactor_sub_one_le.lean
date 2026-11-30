-- Prove2me | Theorems.hex_3b.hex_40.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_cubicFactor_sub_one_le
-- name    : GlobalTheory.CompanionTheory.EulerThree.norm_cubicFactor_sub_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:22:29.720631+00:00
-- url     : https://prove2.me/theorems/3b40a62d-7fa5-52d5-9258-67978848ab87
-- title:
--   Euler Three: norm cubic Factor sub one le
-- statement:
--   The Euler Three construction uses the norm cubic Factor sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnTprodCubicFactor.lean#L74-L84

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree

theorem GlobalTheory.CompanionTheory.EulerThree.norm_cubicFactor_sub_one_le {p : ℕ} (hp : 2 ≤ p) {a b c s : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hs : 1 ≤ s.re) :
    ‖cubicFactor p a b c s - 1‖ ≤ 14 * (p : ℝ) ^ (-s.re) := by sorry
