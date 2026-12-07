-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.live_prefix_increment_product_recovers_next_joint_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:48:49.815104+00:00
-- url     : https://prove2.me/submissions/07685be0-0c65-4e23-a417-949c84ac09fb

import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Function
set_option autoImplicit false

theorem solution {Ω ξ T E : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace T] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure ξ) (μ : Measure ℝ)
    (X : Ω → T) (X' : ξ → T) (D : Ω → ℝ) (D' : ξ → ℝ)
    (hX : Measurable X) (hX' : Measurable X') (hD : Measurable D) (hD' : Measurable D')
    (Y : Ω → E) (Y' : ξ → E) (R : Set Ω) (R' : Set ξ)
    (B : Set T) (hB : MeasurableSet B)
    (decode : T × ℝ → E) (hDecode : Measurable decode)
    (hRead : ∀ᵐ w ∂(P.restrict R), decode (X w,D w) = Y w)
    (hRead' : ∀ᵐ w ∂(Q.restrict R'), decode (X' w,D' w) = Y' w)
    (hPrefix : Measure.map X P = Measure.map X' Q)
    (hL : Measure.map (fun w => (X w,D w)) (P.restrict R) =
      (Measure.map X (P.restrict (X ⁻¹' B))).prod μ)
    (hL' : Measure.map (fun w => (X' w,D' w)) (Q.restrict R') =
      (Measure.map X' (Q.restrict (X' ⁻¹' B))).prod μ) :
    Measure.map (fun w => (X w,Y w)) (P.restrict R) =
      Measure.map (fun w => (X' w,Y' w)) (Q.restrict R') := by
  let f : T × ℝ → T × E := fun v => (v.1,decode v)
  have hf : Measurable f := measurable_fst.prodMk hDecode
  have H : Measure.map (fun w => (X w,D w)) (P.restrict R) =
      Measure.map (fun w => (X' w,D' w)) (Q.restrict R') := by
    rw [hL,hL',← Measure.restrict_map hX hB,← Measure.restrict_map hX' hB,hPrefix]
  have H := congrArg (Measure.map f) H
  rw [Measure.map_map hf (hX.prodMk hD), Measure.map_map hf (hX'.prodMk hD')] at H
  refine (Measure.map_congr ?_).trans (H.trans (Measure.map_congr ?_))
  · filter_upwards [hRead] with w hw
    exact Prod.ext rfl hw.symm
  · filter_upwards [hRead'] with w hw
    exact Prod.ext rfl hw
