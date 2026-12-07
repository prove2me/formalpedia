-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.right_mesh_occupation_lower_fatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:52:26.173492+00:00
-- url     : https://prove2.me/submissions/4e3cd201-e86e-4b97-b6db-d5458f1cf3a9

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (F : Time → Mass) (hRC : ∀ s : Time,
    Tendsto F (nhdsWithin s (Ici s)) (nhds (F s))) (T : ℝ)
    (g : ℕ → ℝ → Time) (hm : ∀ n, Measurable (fun s : ℝ => F (g n s)))
    (hg : ∀ s ∈ Ioc (0 : ℝ) T, Tendsto (fun n => g n s) atTop
      (nhdsWithin s.toNNReal (Ici s.toNNReal))) :
    (∫⁻ s in Ioc (0 : ℝ) T, F s.toNNReal ∂volume) ≤
      liminf (fun n => ∫⁻ s in Ioc (0 : ℝ) T, F (g n s) ∂volume) atTop := by
  let P := (volume : Measure ℝ).restrict (Ioc 0 T)
  calc
    _ = ∫⁻ s, liminf (fun n => F (g n s)) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) T) measurableSet_Ioc] with s hs
      exact ((hRC s.toNNReal).comp (hg s hs)).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le hm
