-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveShiftAverageConverges
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:36.93416+00:00
-- url     : https://prove2.me/submissions/c4653c4e-a24e-423b-8879-2ebd331c1198

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (x : ℝ) (hg : ContinuousAt g x)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (ρ : ℕ → ℝ → ℝ)
    (hρ : ∀ n t, t ∈ Ioo (0:ℝ) (ε n) → 0 ≤ ρ n t)
    (hi : ∀ n, IntegrableOn (ρ n) (Ioo 0 (ε n)))
    (hρ₁ : ∀ n, (∫ t in Ioo (0:ℝ) (ε n), ρ n t) = 1)
    (hI : ∀ n, IntegrableOn (fun t => ρ n t*g (x+t)) (Ioo 0 (ε n))) :
    Tendsto (fun n => ∫ t in Ioo 0 (ε n), ρ n t*g (x+t)) atTop (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨r,hr,hg'⟩ := Metric.continuousAt_iff.mp hg (δ/2) (by linarith)
  filter_upwards [hε (Iio_mem_nhds hr)] with n hn
  let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) (ε n))
  have he : (∫ t, ρ n t*g (x+t) ∂V)-g x =
      ∫ t, ρ n t*(g (x+t)-g x) ∂V := by
    have H := integral_sub (μ := V) (f := fun t => ρ n t*g (x+t))
      (g := fun t => ρ n t*g x) (hI n) ((hi n).mul_const _)
    change (∫ t, ρ n t*g (x+t)-ρ n t*g x ∂V) = _ at H
    rw [integral_mul_const,show (∫ t, ρ n t ∂V) = 1 from hρ₁ n,one_mul] at H
    rw [← H]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by ring)
  change dist (∫ t, ρ n t*g (x+t) ∂V) (g x) < δ
  rw [Real.dist_eq,← Real.norm_eq_abs,he]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  have hB : Integrable (fun t => ρ n t*(g (x+t)-g x)) V := by
    have Hf : (fun t => ρ n t*(g (x+t)-g x)) =
        ((fun t => ρ n t*g (x+t)) - (fun t => ρ n t*g x)) := by
      funext t
      change ρ n t*(g (x+t)-g x) = ρ n t*g (x+t)-ρ n t*g x
      ring
    rw [Hf]
    exact (hI n).sub ((hi n).mul_const (g x))
  have H := integral_mono_ae hB.norm ((hi n).mul_const (δ/2))
    (show ∀ᵐ t ∂V, ‖ρ n t*(g (x+t)-g x)‖ ≤ ρ n t*(δ/2) by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have l : dist (x+t) x < r := by
        rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos ht.1]
        exact ht.2.trans hn
      have h := hg' l
      rw [Real.dist_eq] at h
      rw [norm_mul,Real.norm_eq_abs (ρ n t),abs_of_nonneg (hρ n t ht),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left h.le (hρ n t ht))
  rw [integral_mul_const,show (∫ t, ρ n t ∂V) = 1 from hρ₁ n,one_mul] at H
  exact H.trans_lt (by linarith)
