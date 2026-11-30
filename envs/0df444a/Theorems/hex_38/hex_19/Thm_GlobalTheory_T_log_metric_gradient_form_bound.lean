-- Prove2me | Theorems.hex_38.hex_19.Thm_GlobalTheory_T_log_metric_gradient_form_bound
-- name    : GlobalTheory.T.log_metric_gradient_form_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:10.709365+00:00
-- url     : https://prove2.me/theorems/3819c528-3cc8-567b-8cb7-275ec49cc245
-- title:
--   T: log metric gradient form bound
-- statement:
--   The T construction uses the log metric gradient form bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogMetricGradientFormBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_df.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_metric_gradient_form_bound : ∀ (Cμ CP κ : ℝ) (χ : ℝ → ℝ), 2 * Cμ + 2 < κ → IsCutoff χ → ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (U : Set (ι → ℂ)) (r : (ι → ℂ) → ℝ) (G : (ι → ℂ) → Matrix ι ι ℂ), 0 ≤ Cμ → IsOpen U → ContDiffOn ℝ ∞ r U → (∀ z ∈ U, Real.exp 1 ≤ r z) → (∀ z ∈ U, (G z).PosSemidef) → (∀ z ∈ U, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) fun ξ η => CP * formOf (G z) ξ η) → (∀ z ∈ U, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (G z))) → ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, 2 ≤ R → WeightBound K Cμ U r (fun z => t * cutWeight χ κ R r z) G := by sorry
