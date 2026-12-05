-- Prove2me | Theorems.hex_0b.hex_9a.Thm_GlobalTheory_LieLin_lie_eq_zero
-- name    : GlobalTheory.LieLin.lie_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:41.56698+00:00
-- url     : https://prove2.me/theorems/0b9a23bd-0f15-58e8-9b10-634e45b577e0
-- title:
--   Lie Lin: lie eq zero
-- statement:
--   The Lie Lin construction uses the lie eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentLinearKillsIntegral.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupDualTangentLinearKillsIntegral.lean#L38-L43

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_39.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffNmul
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartEvNmulPowSelf
import Definitions.hex_3e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieLin
variable {p : ℕ} {O : Type} [CommRing O]
variable {G : PDivGroup p O}

theorem GlobalTheory.LieLin.lie_eq_zero [IsHausdorff (Ideal.span {(p : O)}) O] (l : G.dual.Lie)
    (h : ∀ (n : ℕ) (w : G.dual.omega) (φ : CartierDual O (G.A n)), PDiv.dUnit O φ = w.1 n →
      φ 1 = 0 → (p : O) ^ n ∣ l w) : l = 0 := by sorry
