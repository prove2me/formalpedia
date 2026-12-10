-- Prove2me | Theorems.hex_2d.hex_d3.Thm_GlobalTheory_T_metric_smooth_biholomorphic_transfer
-- name    : GlobalTheory.T.metric_smooth_biholomorphic_transfer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:32:34.605298+00:00
-- url     : https://prove2.me/theorems/2dd35416-77a8-5dae-a95a-d2624e6da7de
-- title:
--   T: metric smooth biholomorphic transfer
-- statement:
--   The T construction uses the metric smooth biholomorphic transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricSmoothBiholomorphicTransferStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricSmoothBiholomorphicTransferStatement.lean#L8-L9

import Mathlib
import Definitions.hex_84.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransfer
import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransferStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.metric_smooth_biholomorphic_transfer : ∀ (d : ℕ) (U U' : Set (ReciprocityTheory.L2DbarEstimates.V d)) (τ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (b b' : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ), IsOpen U → DifferentiableOn ℂ τ U → Set.MapsTo τ U U' → (∀ k l, ContDiffOn ℝ ∞ (fun v => b' v k l) U') → (∀ v ∈ U, ∀ ξ ζ : ReciprocityTheory.L2DbarEstimates.V d, (ξ.ofLp ᵥ* b v) ⬝ᵥ star ζ.ofLp = ((fderiv ℂ τ v ξ).ofLp ᵥ* b' (τ v)) ⬝ᵥ star (fderiv ℂ τ v ζ).ofLp) → ∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U := by sorry
