-- Prove2me | Theorems.hex_1a.hex_1d.Thm_RefractedLevy2010_Bridges_localCausalConvolutionContinuous
-- name    : RefractedLevy2010.Bridges.localCausalConvolutionContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:03:08.389709+00:00
-- url     : https://prove2.me/theorems/1a1d316d-02dc-5b69-aa0c-7cdcb7ac9920
-- title:
--   Locally integrable causal convolution with a bounded-on-compacts scale is continuous
-- statement:
--   For any observation point, dominate the convolution on a compact interval by the maximum scale value times the integrable kernel. The possible endpoint discontinuity affects only one Lebesgue-null integration point.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.localCausalConvolutionContinuous (J V : ℝ → ℝ) (hJ : Measurable J) (hnJ : ∀ s, 0 ≤ J s)
    (hiJ : ∀ R : ℝ, 0 ≤ R → IntegrableOn J (Ioc 0 R))
    (hV : ContinuousOn V (Ici 0)) (hV0 : ∀ x : ℝ, x < 0 → V x = 0)
    (hmV : MonotoneOn V (Ici 0)) (hnV : ∀ x, 0 ≤ V x) :
    (∀ x : ℝ, IntegrableOn (fun s => J s * V (x-s)) (Ioi 0)) ∧
    Continuous (fun x => ∫ s in Ioi (0 : ℝ), J s * V (x-s))  := by sorry
