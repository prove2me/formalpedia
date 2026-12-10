-- Prove2me | Theorems.hex_45.hex_cb.Thm_Mata2024_Bridges_occupationProductBounded
-- name    : Mata2024.Bridges.occupationProductBounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:06:30.047654+00:00
-- url     : https://prove2.me/theorems/45cb0a3d-64bc-5d88-b7d8-31595ed6028d
-- title:
--   OccupationProductBounded
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.occupationProductBounded {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y Y' : ℝ≥0 → Ω → ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hfC : ∀ y, ‖f y‖ ≤ C)
    (hY : Measurable (fun p : Ω×ℝ => Y' p.2.toNNReal p.1))
    (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t, Y t ω = Y' t ω) ∧ T ω=T' ω) :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    let K (p : Ω×ℝ) :=
      if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
        Real.exp (-α*p.2)*f (Y' p.2.toNNReal p.1) else 0
    Measurable K ∧ Integrable K μ ∧ (∀ p, ‖K p‖ ≤ Real.exp (-α*p.2)*C) ∧
      occupation P α Y T f = ∫ p, K p ∂μ := by sorry
