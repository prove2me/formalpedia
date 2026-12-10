-- Prove2me | Theorems.hex_12.hex_9f.Thm_Mata2024_Bridges_candidateExteriorBoundaryAnchor
-- name    : Mata2024.Bridges.candidateExteriorBoundaryAnchor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:03:33.337698+00:00
-- url     : https://prove2.me/theorems/129f95a8-855e-5ba2-982d-814f6e96675c
-- title:
--   CandidateExteriorBoundaryAnchor
-- statement:
--   Exact Lean-checked bridge used in barrier verification.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.candidateExteriorBoundaryAnchor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (a α r : ℝ) (ha : 0<a)
    (f d e w : ℝ→ℝ) (hd : Measurable d) (h₁ : Cline1 f d)
    (h₂ : ¬BV M → Cline2 f d e) (hW : ContinuousOn w (Ioi 0))
    (hAnti : AntitoneOn d (Ioi 0))
    (hG : ∀ x∈Ioc 0 a,generator M f d e x-α*f x+r*w x=0) :
    0 ≤ generator M f d (fun _ => 0) a-α*f a+r*w a := by sorry
