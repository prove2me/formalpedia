-- Prove2me | Theorems.hex_1f.hex_1d.Thm_Noba2021_Bridges_jumpIntegralContinuityFromEnvelope
-- name    : Noba2021.Bridges.jumpIntegralContinuityFromEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:10:52.005918+00:00
-- url     : https://prove2.me/theorems/1f1dcdec-de3a-546d-9fd6-f77c8769b821
-- title:
--   Continuity from an integrable jump envelope
-- statement:
--   Dominated convergence gives continuity of the generator jump integral on the positive half-line.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_eb.hex_88.Thm_Noba2021_Bridges_uniformAffineJumpEnvelope
import Theorems.hex_0d.hex_a5.Thm_Noba2021_Bridges_cutoffEnvelopeIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.jumpIntegralContinuityFromEnvelope (μ : Measure ℝ) (hν : IsLevyMeasure μ) (f d k g : ℝ → ℝ)
    (hf : Cline1 f d) (hk : ContinuousOn k (Ioi 0)) (hb : LocBound k (Ioi 0))
    (hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ)
    (hsmall : ∀ x₀ > 0, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      IntegrableOn g {z : ℝ | |z| < r} μ ∧ ∀ x z, |x-x₀| < r → |z| < r →
        |jumpIntegrand f k x z| ≤ C*g z) :
    ContinuousOn (fun x => ∫ z, jumpIntegrand f k x z ∂μ) (Ioi 0) := by sorry
