-- Prove2me | Theorems.hex_12.hex_21.Thm_GroundTheory_PAdicHodge_Laurent_unitApprox_iter
-- name    : GroundTheory.PAdicHodge.Laurent.unitApprox_iter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:00.757397+00:00
-- url     : https://prove2.me/theorems/1221d9a4-2bc4-4bfe-aec0-655447eb9c6f
-- title:
--   Laurent: unit Approx iter
-- statement:
--   The Laurent construction uses the unit Approx iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L338-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L338-L390

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.unitApprox_iter (hr : 0 < r) (hrs' : r ≤ s') (hs's : s' ≤ s) (hs1 : s < 1)
    (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) (hn₀ : q' ≤ s ^ n₀)
    (hconv : ∀ ρ ∈ Set.Icc r s, ConvergesAt t ρ) (hμ : ∀ ρ ∈ Set.Icc r s, gaussNorm t ρ ≤ μ)
    (hμ1 : μ < 1) (j : ℕ) :
    ∃ W V t' : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt W ρ ∧ ConvergesAt V ρ) ∧
      cmul W V = Pi.single 0 1 ∧
      (∀ ρ ∈ Set.Icc r s, ConvergesAt t' ρ ∧ gaussNorm t' ρ ≤ μ) ∧
      (∀ ρ ∈ Set.Icc r s', gaussNorm t' ρ ≤ max ((s' / s) ^ n₀) (μ ^ (2 ^ j))) ∧
      Pi.single 0 1 + t = cmul W (Pi.single 0 1 + t') := by sorry
