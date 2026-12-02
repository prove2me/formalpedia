-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_Ico_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:08.325168+00:00
-- url     : https://prove2.me/submissions/fe5c5cee-c509-469c-a5b0-c3e9f622b149

module
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Theorems.hex_b3.hex_cf.Thm_Besicovitch_Example_cellCount_le
public import Theorems.hex_03.hex_a8.Thm_Besicovitch_Example_graphMap_image_Ico_subset
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos
public import Theorems.hex_24.hex_56.Thm_Besicovitch_Example_diam_graphMap_image_cell_le
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_64.hex_0a.Thm_Besicovitch_Example_tendsto_cellLength
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) :
    μH[1] (graphMap '' Ico a b) ≤ ENNReal.ofReal (2 * (b - a)) := by
  -- covering at level `n`, with diameters `≤ 2 * cellLength n → 0`
  have hr : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * cellLength n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using tendsto_cellLength.const_mul 2
  have key := Measure.hausdorffMeasure_le_liminf_sum 1 (graphMap '' Ico a b)
    (fun n : ℕ ↦ ENNReal.ofReal (2 * cellLength n)) hr
    (fun n (k : Fin (cellCount n a b)) ↦ graphMap '' cell n (cellIndex n a + k))
    ((eventually_ge_atTop 1).mono fun n hn k ↦ diam_graphMap_image_cell_le hn _)
    (Eventually.of_forall fun n ↦ graphMap_image_Ico_subset a b)
  refine key.trans ?_
  -- each level-`n` sum is at most `cellCount * 2 cellLength ≤ 2 (b - a) + 4 cellLength n`
  have hsum : ∀ n : ℕ, 1 ≤ n →
      ∑ k : Fin (cellCount n a b),
        Metric.ediam (graphMap '' cell n (cellIndex n a + k)) ^ (1 : ℝ) ≤
        ENNReal.ofReal (2 * (b - a) + 4 * cellLength n) := by
    intro n hn
    calc ∑ k : Fin (cellCount n a b),
          Metric.ediam (graphMap '' cell n (cellIndex n a + k)) ^ (1 : ℝ)
        ≤ ∑ _k : Fin (cellCount n a b), ENNReal.ofReal (2 * cellLength n) := by
          gcongr with k
          rw [ENNReal.rpow_one]; exact diam_graphMap_image_cell_le hn _
      _ = (cellCount n a b : ℝ≥0∞) * ENNReal.ofReal (2 * cellLength n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((cellCount n a b : ℝ) * (2 * cellLength n)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * (b - a) + 4 * cellLength n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hc := cellCount_le n hab
          have hpos := cellLength_pos n
          calc (cellCount n a b : ℝ) * (2 * cellLength n)
              ≤ ((b - a) / cellLength n + 2) * (2 * cellLength n) := by gcongr
            _ = 2 * (b - a) + 4 * cellLength n := by field_simp; ring
  -- and the right-hand sides tend to `2 (b - a)`
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * (b - a) + 4 * cellLength n)) atTop
      (𝓝 (ENNReal.ofReal (2 * (b - a)))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_cellLength.const_mul 4).const_add (2 * (b - a))
  calc liminf (fun n : ℕ ↦ ∑ k : Fin (cellCount n a b),
        Metric.ediam (graphMap '' cell n (cellIndex n a + k)) ^ (1 : ℝ)) atTop
      ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (2 * (b - a) + 4 * cellLength n)) atTop :=
        liminf_le_liminf ((eventually_ge_atTop 1).mono hsum)
    _ = ENNReal.ofReal (2 * (b - a)) := hlim.liminf_eq
end Besicovitch.Example
