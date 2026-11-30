-- Prove2me | solution 1 for RGGThreshold.rb_rgg_mass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:55:16.077915+00:00
-- url     : https://prove2.me/submissions/47a93402-4991-4652-918a-207cc972ffb0

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

lemma RBA_unifSphere_prob (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (RGGDetect.unifSphere d) := by
  constructor
  unfold RGGDetect.unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  have h0 : volume.toSphere (Set.univ : Set (RGGDetect.Sph d)) ≠ 0 := by
    intro h
    rw [Measure.measure_univ_eq_zero, Measure.toSphere_eq_zero_iff_finrank] at h
    simp at h; omega
  exact ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)

lemma RBA_meas_ip {n d : ℕ} (i j : Fin n) :
    Measurable fun x : RGGDetect.Config n d => RGGDetect.ip (x i) (x j) := by
  unfold RGGDetect.ip
  exact Measurable.inner (measurable_subtype_coe.comp (measurable_pi_apply i))
    (measurable_subtype_coe.comp (measurable_pi_apply j))

lemma RBA_meas_rggEq {n d : ℕ} (τ : ℝ) (H : SimpleGraph (Fin n)) :
    MeasurableSet {x : RGGDetect.Config n d | RGGDetect.rggGraph τ x = H} := by
  have : {x : RGGDetect.Config n d | RGGDetect.rggGraph τ x = H} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | (i ≠ j ∧ τ ≤ RGGDetect.ip (x i) (x j)) ↔ H.Adj i j} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i j; rw [← h]; rfl
    · intro h; ext i j; exact h i j
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hA : H.Adj i j
  · simp only [hA, iff_true]
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const (RBA_meas_ip i j))
  · simp only [hA, iff_false]
    exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const (RBA_meas_ip i j))).compl

lemma RBA_sum_fiber {n d : ℕ} (hd : 1 ≤ d) (τ : ℝ) (T : Finset (SimpleGraph (Fin n))) :
    ∑ H ∈ T, (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x = H} =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x ∈ T} := by
  haveI := RBA_unifSphere_prob d hd
  have hU : {x : RGGDetect.Config n d | RGGDetect.rggGraph τ x ∈ T} =
      ⋃ H ∈ T, {x | RGGDetect.rggGraph τ x = H} := by
    ext x; simp
  rw [hU, measureReal_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun x ha hb => hab (ha.symm.trans hb)
  · intro H _; exact RBA_meas_rggEq τ H

open Classical in
theorem solution (n d : ℕ) (τ : ℝ) (hd : 1 ≤ d) :
    (∀ H : SimpleGraph (Fin n), (RGGDetect.rggLaw n d τ).real {H} =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x = H}) ∧
    ∑ H : SimpleGraph (Fin n), (RGGDetect.rggLaw n d τ).real {H} = 1 ∧
    (∀ S : Set (SimpleGraph (Fin n)), ∑ H : SimpleGraph (Fin n),
      (if H ∈ S then (RGGDetect.rggLaw n d τ).real {H} else 0) =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x ∈ S}) := by
  classical
  haveI := RBA_unifSphere_prob d hd
  have h1 : ∀ H : SimpleGraph (Fin n), (RGGDetect.rggLaw n d τ).real {H} =
      (RGGDetect.prior n d).real {x | RGGDetect.rggGraph τ x = H} := by
    intro H
    unfold RGGDetect.rggLaw
    rw [measureReal_def, Measure.coe_finset_sum, Finset.sum_apply, Finset.sum_eq_single H]
    · simp [measureReal_def]
    · intro G _ hG; simp [Measure.dirac_apply, hG]
    · simp
  refine ⟨h1, ?_, ?_⟩
  · simp_rw [h1]
    rw [RBA_sum_fiber hd τ Finset.univ]
    simp only [Finset.mem_univ, Set.setOf_true]
    unfold RGGDetect.prior
    simp
  · intro S
    rw [← Finset.sum_filter]
    simp_rw [h1]
    rw [RBA_sum_fiber hd τ]
    congr 1; ext x; simp
