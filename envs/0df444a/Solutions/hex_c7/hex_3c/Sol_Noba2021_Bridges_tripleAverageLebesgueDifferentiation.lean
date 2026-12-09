-- Prove2me | solution 1 for Noba2021.Bridges.tripleAverageLebesgueDifferentiation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:18.157887+00:00
-- url     : https://prove2.me/submissions/45925a4a-73e4-4dfb-aa55-d11dd5b1ff0a

import Theorems.hex_25.hex_22.Thm_Noba2021_Bridges_tripleAverageNormBound
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume,
      Tendsto (fun ε : ℝ =>
        let A (g : ℝ → ℝ) (y : ℝ) := (∫ s in ε..2*ε, g (y+s))/ε
        A (A (A f)) x) (𝓝[>] (0:ℝ)) (𝓝 (f x)) := by
  let R (t : ℝ) := 7*t
  have ht : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto (fun t : ℝ => t) (𝓝 (0:ℝ)) (𝓝 0) := tendsto_id
    simpa [R] using (H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).const_mul (7:ℝ)
  have ht' : Tendsto R (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact mul_pos (by norm_num) (show 0<t from hp)
  have hI (a b : ℝ) : IntervalIntegrable f volume a b :=
    (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf 1] with x hx
  have H := hx (fun _ : ℝ => x) R ht' (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have H : 0 ≤ 7*t := by linarith [(show 0<t from ht)]
    rw [one_mul]; exact Metric.mem_closedBall_self H)
  rw [← tendsto_sub_nhds_zero_iff]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H' := H.const_mul (14:ℝ)
  simp only [mul_zero] at H'
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0<ε := hε
  have H₀ := Noba2021.Bridges.tripleAverageNormBound f hI ε hp x
  simp only [Real.norm_eq_abs]
  refine H₀.trans_eq ?_
  have hV : volume.real (Metric.closedBall x (R ε))=14*ε := by
    rw [Real.closedBall_eq_Icc,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by unfold R; linarith)]
    unfold R
    ring
  rw [setAverage_eq,smul_eq_mul,hV,Real.closedBall_eq_Icc]
  simp only [R,Real.norm_eq_abs]
  field_simp [hp.ne']
