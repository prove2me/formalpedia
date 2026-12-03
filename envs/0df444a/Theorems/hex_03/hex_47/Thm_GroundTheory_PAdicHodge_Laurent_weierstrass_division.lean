-- Prove2me | Theorems.hex_03.hex_47.Thm_GroundTheory_PAdicHodge_Laurent_weierstrass_division
-- name    : GroundTheory.PAdicHodge.Laurent.weierstrass_division
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:30.619826+00:00
-- url     : https://prove2.me/theorems/0347be94-1dd3-5667-835d-2a3cae6189a1
-- title:
--   Laurent: weierstrass division
-- statement:
--   The Laurent construction uses the weierstrass division property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L415-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L415-L532

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.weierstrass_division {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) (hLH : L ≤ H)
    (hs : ∀ n, n < L ∨ H < n → P n = 0) (hPL : P L ≠ 0) (hPH : P H ≠ 0)
    (hin : ∀ i, ‖P i‖ * τ₁ ^ i ≤ ‖P L‖ * τ₁ ^ L) (hout : ∀ i, ‖P i‖ * τ₂ ^ i ≤ ‖P H‖ * τ₂ ^ H)
    {h : ℤ → K} (h₁ : ConvergesAt h τ₁) (h₂ : ConvergesAt h τ₂) :
    ∃ q r : ℤ → K, ConvergesAt q τ₁ ∧ ConvergesAt q τ₂ ∧ (∀ n, n < L ∨ H < n → r n = 0) ∧
      h = cmul q P + r ∧
      gaussNorm q τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
      gaussNorm q τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) ∧
      gaussNorm r τ₁ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
        gaussNorm P τ₁ ∧
      gaussNorm r τ₂ ≤ max (gaussNorm h τ₁ / gaussNorm P τ₁) (gaussNorm h τ₂ / gaussNorm P τ₂) *
        gaussNorm P τ₂ := by sorry
