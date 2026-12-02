-- Prove2me | Theorems.hex_0b.hex_34.Thm_DeGiorgi_super_tendsto_eLpNorm_zero_of_dominated
-- name    : DeGiorgi.super_tendsto_eLpNorm_zero_of_dominated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:11.846851+00:00
-- url     : https://prove2.me/theorems/0b34679e-60cc-5367-9bf8-308badb67298
-- title:
--   De Giorgi: super tendsto e Lp Norm zero of dominated
-- statement:
--   The De Giorgi construction uses the super tendsto e Lp Norm zero of dominated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L170-L219
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L170-L219

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
omit [NeZero d]

theorem DeGiorgi.super_tendsto_eLpNorm_zero_of_dominated
    {μ : Measure E}
    {F : ℕ → E → ℝ} {H : E → ℝ}
    (hH_memLp : MemLp H 2 μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hF_ae : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => F n x) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => eLpNorm (F n) 2 μ) Filter.atTop (nhds 0) := by sorry
