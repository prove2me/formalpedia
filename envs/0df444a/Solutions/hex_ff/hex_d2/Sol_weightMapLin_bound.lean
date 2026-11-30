-- Prove2me | solution 1 for weightMapLin_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:11.859584+00:00
-- url     : https://prove2.me/submissions/60caa97e-e11a-480d-9c44-5f02d0846a10

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (φ : BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ) :
    ‖weightMapLin ha hA φ‖ ≤ ((measureUnivNNReal (volume.restrict (ball (0 : ℂ) 1)) : ℝ) ^ (2 : ENNReal).toReal⁻¹ * A) * ‖φ‖ := by
  haveI : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 1)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_ball_self one_pos))
  rw [mul_assoc]
  refine Lp.norm_le_of_ae_bound (by positivity) ?_
  filter_upwards [(memLp_weight_extDisk ha hA φ).coeFn_toLp,
    ae_restrict_mem measurableSet_ball] with z hz hzb
  change ‖((memLp_weight_extDisk ha hA φ).toLp _ : ℂ → ℝ) z‖ ≤ _
  rw [hz, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hA z hzb) (abs_extDisk_le φ z) (abs_nonneg _) hA0
