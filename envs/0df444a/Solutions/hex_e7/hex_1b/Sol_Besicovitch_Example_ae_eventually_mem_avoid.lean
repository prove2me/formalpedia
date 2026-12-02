-- Prove2me | solution 1 for Besicovitch.Example.ae_eventually_mem_avoid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:22.018472+00:00
-- url     : https://prove2.me/submissions/1c73ee68-3a76-47b6-a2fd-16a93df03027

module
public import Definitions.hex_0c.hex_10.Def_Besicovitch_Example_Avoid
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_00.hex_2c.Def_Besicovitch_Example_Density
public import Theorems.hex_60.hex_e0.Thm_Besicovitch_Example_measure_inter_closedBall_le
public import Theorems.hex_08.hex_07.Thm_Besicovitch_Example_tendsto_margin
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_02.hex_cf.Thm_Besicovitch_Example_margin_pos
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {L : ℝ≥0} {A : Set ℝ}
    (hg : LipschitzOnWith L besicovitchFun A) :
    ∀ᵐ x ∂(volume.restrict A), ∀ᶠ n in atTop, x ∈ avoid (L : ℝ) n := by
  filter_upwards [_root_.Besicovitch.ae_tendsto_measure_inter_div volume A] with x hx
  by_contra hcon
  rw [not_eventually] at hcon
  -- the density exceeds `4/5` at all small radii
  have hdens : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (4 / 5) <
      volume (A ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) :=
    hx.eventually (eventually_gt_nhds (ENNReal.ofReal_lt_one.mpr (by norm_num)))
  obtain ⟨ρ, hρ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hdens
  rw [mem_Ioi] at hρ
  -- pick a bad level whose margin is small
  have hsmall : ∀ᶠ n in atTop, 1 ≤ n ∧ 2 * margin (L : ℝ) n < ρ := by
    refine (eventually_ge_atTop 1).and ?_
    have := (tendsto_margin (L : ℝ) L.coe_nonneg).const_mul 2
    rw [mul_zero] at this
    exact this.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨n, hbad, hn1, hnρ⟩ := (hcon.and_eventually hsmall).exists
  set m := margin (L : ℝ) n with hm
  have hmpos : 0 < m := margin_pos L.coe_nonneg hn1
  -- at radius `2 * m` the density is at most `3/4`
  obtain ⟨i, hi⟩ : ∃ i : ℤ, |x - gridPoint n i| < m := by
    simpa [avoid, not_forall, not_le] using hbad
  have hkey := measure_inter_closedBall_le hg hn1 hi
  have hballvol : volume (Metric.closedBall x (2 * m)) = ENNReal.ofReal (4 * m) := by
    rw [Real.volume_closedBall]; congr 1; ring
  have hmem : 2 * m ∈ Ioo 0 ρ := ⟨by linarith, hnρ⟩
  have hlt := hsub hmem
  simp only [Set.mem_setOf_eq] at hlt
  rw [hballvol, ENNReal.lt_div_iff_mul_lt (Or.inl (by simp [hmpos]))
    (Or.inl ENNReal.ofReal_ne_top)] at hlt
  rw [← ENNReal.ofReal_mul (by norm_num)] at hlt
  have hcontra := hlt.trans_le hkey
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hcontra
  linarith
end Besicovitch.Example
