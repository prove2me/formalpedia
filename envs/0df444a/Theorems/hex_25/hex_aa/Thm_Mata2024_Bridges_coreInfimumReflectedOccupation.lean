-- Prove2me | Theorems.hex_25.hex_aa.Thm_Mata2024_Bridges_coreInfimumReflectedOccupation
-- name    : Mata2024.Bridges.coreInfimumReflectedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:26:03.055541+00:00
-- url     : https://prove2.me/theorems/25aa6a54-a717-582e-82d1-72ae42e1ec77
-- title:
--   CoreInfimumReflectedOccupation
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

theorem Mata2024.Bridges.coreInfimumReflectedOccupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ→ℝ) (W : ℝ→ℝ→ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) (hW : HasSourceScaleFamily ψ W)
    (q b x C : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b) (hC : 0≤C) (hCw : Continuous (W q))
    (hK : ∀ y∈Ioo 0 b,0≤W q (b-y)*Zscale q (W q) (b-x)/Zscale q (W q) b-W q ((b-x)-y))
    (hX : Measurable (fun p : ℝ≥0×Ω => reflectAtInf D.X (b-x) p.1 p.2))
    (hT : Measurable (fun ω => (reflectedInfExit D.X (b-x) b ω:ℝ≥0∞)))
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    (∫ ω, ∫ t in Ici (0:ℝ),
      if (t.toNNReal:WithTop ℝ≥0)<reflectedInfExit D.X (b-x) b ω
      then Real.exp (-q*t)*f (b-reflectAtInf D.X (b-x) t.toNNReal ω) else 0 ∂volume ∂P) =
      Zscale q (W q) (b-x)*(∫ y in Ioo (0:ℝ) b,W q (b-y)/Zscale q (W q) b*f (b-y))-
        ∫ y in Ioo (0:ℝ) b,f (b-y)*W q ((b-x)-y) := by sorry
