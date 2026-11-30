-- Prove2me | Theorems.hex_36.hex_36.Thm_GlobalTheory_CompanionTheory_CfFJ_circle_cont
-- name    : GlobalTheory.CompanionTheory.CfFJ.circle_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:51:19.048961+00:00
-- url     : https://prove2.me/theorems/36366f74-a64a-40ac-8fa0-c233ce9a040a
-- title:
--   Cf FJ: circle cont
-- statement:
--   The Cf FJ construction uses the circle cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CircleZero.lean#L144-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CircleZero.lean#L144-L159

import Mathlib
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CfFJ
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {U : Set ℂ}
variable [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} {κ : Y → ℂ}

theorem GlobalTheory.CompanionTheory.CfFJ.circle_cont {e : ℂ → Z → ℂ} (hc : ContinuousOn (fun q : ℂ × Z => e q.1 q.2) (U ×ˢ univ)) {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hS : sphere c R ⊆ U) {a : ℂ → ℂ} (ha : ContinuousOn a (sphere c R)) :
    Continuous fun z => ∮ w in C(c, R), a w * e w z := by sorry
