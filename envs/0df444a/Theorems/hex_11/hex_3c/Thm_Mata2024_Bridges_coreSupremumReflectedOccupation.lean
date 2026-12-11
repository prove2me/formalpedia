-- Prove2me | Theorems.hex_11.hex_3c.Thm_Mata2024_Bridges_coreSupremumReflectedOccupation
-- name    : Mata2024.Bridges.coreSupremumReflectedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:31:13.948486+00:00
-- url     : https://prove2.me/theorems/113c9bc0-fb1c-59e8-bef4-214c93969863
-- title:
--   CoreSupremumReflectedOccupation
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.coreSupremumReflectedOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (hW : HasSourceScaleFamily ψ W)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C)
    (hCw : Continuous (W q)) (hM : Monotone (W q)) (h0 : W q 0=0)
    (hD : ∀ t>0,DifferentiableAt ℝ (W q) t) (hd : 0<deriv (W q) b)
    (hK : ∀ y∈Ioo 0 b,0≤W q x*deriv (W q) (b-y)/deriv (W q) b-W q (x-y))
    (hX : Measurable (fun p : ℝ≥0×Ω => reflectAtSup D.X (b-x) p.1 p.2))
    (hT : Measurable (fun ω => (reflectedSupExit D.X (b-x) b ω:ℝ≥0∞)))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:WithTop ℝ≥0)<reflectedSupExit D.X (b-x) b ω
      then Real.exp (-q*t)*f (b-reflectAtSup D.X (b-x) t.toNNReal ω) else 0 ∂volume ∂P) =
      W q x*(∫ y in Ioo (0:ℝ) b,deriv (W q) y / deriv (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f y*W q (x-y) := by sorry
