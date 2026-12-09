-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.averageDerivativeOffOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:46:49.710704+00:00
-- url     : https://prove2.me/submissions/04c79bd3-ee05-4346-afc5-455267c30c62

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (K k ρ : ℝ → ℝ) (M : ℝ≥0) (hK : LipschitzWith M K)
    (hk : Measurable k) (hρ : Measurable ρ)
    (ε x : ℝ) (hρI : IntegrableOn ρ (Ioo 0 ε))
    (hI : IntegrableOn (fun t => ρ t*K (x+t)) (Ioo 0 ε))
    (hD : ∀ s ≠ 0, HasDerivAt K (k s) s) :
    HasDerivAt (fun y => ∫ t in Ioo 0 ε, ρ t*K (y+t))
      (∫ t in Ioo 0 ε, ρ t*k (x+t)) x := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 ε)
  let F (y t : ℝ) := ρ t*K (y+t)
  let B (t : ℝ) := (M:ℝ)*|ρ t|
  have hBm : Integrable B μ := hρI.abs.const_mul _
  have hFm (y : ℝ) : AEStronglyMeasurable (F y) μ :=
    (hρ.mul (hK.continuous.measurable.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  have hkm : AEStronglyMeasurable (fun t => ρ t*k (x+t)) μ :=
    (hρ.mul (hk.comp (measurable_const.add measurable_id))).aestronglyMeasurable
  have hLip (t : ℝ) : LipschitzOnWith (Real.nnabs (B t)) (fun y => F y t) univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have H := hK.dist_le_mul (a+t) (b+t)
    have hsub : a+t-(b+t)=a-b := by ring
    rw [Real.dist_eq,Real.dist_eq,hsub] at H
    rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs]
    change |ρ t*K (a+t)-ρ t*K (b+t)| ≤ abs ((M:ℝ)*|ρ t|) * |a-b|
    rw [← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg M.coe_nonneg (abs_nonneg _))]
    calc
      _ ≤ |ρ t| * ((M:ℝ) * |a-b|) := mul_le_mul_of_nonneg_left H (abs_nonneg _)
      _ = _ := by ring
  have hN : ∀ᵐ t : ℝ ∂volume, t ≠ -x := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using measure_singleton (-x)
  have hc : ∀ᵐ t ∂μ, HasDerivAt (F · t) (ρ t*k (x+t)) x := by
    filter_upwards [ae_restrict_of_ae hN] with t ht
    have hx : x+t ≠ 0 := fun h => ht (by linarith)
    have H := ((hD _ hx).comp x ((hasDerivAt_id' x).add_const t)).const_mul (ρ t)
    simpa only [F,Function.comp_def,mul_one] using H
  exact (hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (F := F)
    (bound := B) univ_mem (Eventually.of_forall hFm) hI hkm
    (Eventually.of_forall hLip) hBm hc).2
