-- Prove2me | Theorems.hex_3f.hex_44.Thm_Kyprianou_Ch09_admissibleStoppedGainUpperV1
-- name    : Kyprianou.Ch09.admissibleStoppedGainUpperV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:32:16.226199+00:00
-- url     : https://prove2.me/theorems/3f441564-b475-587b-ab76-2f701516428e
-- title:
--   Actual terminal reward is bounded by a dominating discounted supermartingale
-- statement:
--   The stopped gain at any extended stopping time is integrable and bounded in expectation by the dominating initial value, with the given terminal gain on infinite stops.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_df.hex_bc.Thm_Kyprianou_Ch09_boundedRightContinuousSupermartingaleStoppingV1
import Theorems.hex_d3.hex_96.Thm_Kyprianou_Ch09_boundedAEStoppedEvaluationV1
import Theorems.hex_b1.hex_47.Thm_Kyprianou_Ch09_nonnegativeLimitExpectationLeV1

open MeasureTheory Filter Set Topology
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch09.admissibleStoppedGainUpperV1 {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (G v : ℝ → ℝ) (x q : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (terminal : Ω → ℝ)
    (hXm : ∀ t, AEMeasurable (X t) P)
    (hXr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hG : Measurable G) (hGn : ∀ z, 0 ≤ G z) (hdom : ∀ z, G z ≤ v z)
    (hTer : ∀ᵐ w ∂P, Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * G (x+X t w))
      atTop (𝓝 (terminal w)))
    (hVr : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q*(s:ℝ))*v (x+X s w)) (Ici t) t)
    (hV : Supermartingale (fun (t : ℝ≥0) w => Real.exp (-q*(t:ℝ))*v (x+X t w)) F P) :
    let g (w : Ω) := match τ w with
      | ⊤ => terminal w
      | (t : ℝ≥0) => Real.exp (-q*(t:ℝ))*G (x+X t w)
    Integrable g P ∧ (∫ w, g w ∂P) ≤ ∫ w, Real.exp (-q*(0:ℝ))*v (x+X 0 w) ∂P := by sorry
