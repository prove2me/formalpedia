-- Prove2me | Theorems.hex_3f.hex_a3.Thm_Mata2024_Bridges_leftKilledOccupationLimit
-- name    : Mata2024.Bridges.leftKilledOccupationLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:06:58.049047+00:00
-- url     : https://prove2.me/theorems/3fa3959a-50ca-595f-b712-95765d667677
-- title:
--   LeftKilledOccupationLimit
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.leftKilledOccupationLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α C a : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 a)) (hba : ∀ n, b n < a)
    (D : ℝ≥0 → Ω → ℝ) (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0)
    (hT : ∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω)))
    (hle : ∀ ω n, Tn n ω ≤ T ω)
    (hD : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a)
    (f g : ℝ → ℝ) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hfg : ∀ y > 0, Tendsto f (𝓝[<] y) (𝓝 (g y)))
    (hY : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1))
    (hTm : ∀ n, Measurable (fun ω => (Tn n ω : ℝ≥0∞))) (hf : Measurable f) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (z : ℝ) (U : Ω → WithTop ℝ≥0) (u : ℝ→ℝ) (p : Ω×ℝ) :=
      if (p.2.toNNReal : WithTop ℝ≥0) < U p.1 then
        Real.exp (-α*p.2)*u (z-D p.2.toNNReal p.1) else 0
    Tendsto (fun n => ∫ p, K (b n) (Tn n) f p ∂μ) atTop (𝓝 (∫ p, K a T g p ∂μ)) := by sorry
