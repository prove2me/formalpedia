-- Prove2me | solution 1 for analyticOnNhd_integral_of_locally_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:21.485782+00:00
-- url     : https://prove2.me/submissions/6b5378d6-a222-47f8-9a8b-83ac3cb138d1

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Complex.Schwarz
public import Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_5f.hex_7c.Thm_analyticOnNhd_integral_of_dominated_of_fderiv_le
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
theorem _root_.solution
    {μ : Measure α} {U : Set (ι → ℂ)} {F : (ι → ℂ) → α → ℂ}
    (hU : IsOpen U)
    (hmeas : ∀ x ∈ U, AEStronglyMeasurable (F x) μ)
    (hderivmeas : ∀ x ∈ U,
      AEStronglyMeasurable (fun a => fderiv ℂ (F · a) x) μ)
    (hhol : ∀ᵐ a ∂μ, AnalyticOnNhd ℂ (F · a) U)
    (hdom : ∀ x ∈ U, ∃ (s : Set (ι → ℂ)) (bound : α → ℝ),
      s ∈ nhds x ∧ Integrable bound μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ s, ‖F y a‖ ≤ bound a) :
    AnalyticOnNhd ℂ (fun x => ∫ a, F x a ∂μ) U := by
  apply analyticOnNhd_integral_of_dominated_of_fderiv_le hU
  intro x hx
  obtain ⟨s, bound, hs, hboundInt, hbound⟩ := hdom x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hU.mem_nhds hx))
  have hsub : ball x ε ⊆ U := fun y hy => (hball hy).2
  have hbnd : ∀ᵐ a ∂μ, ∀ y ∈ ball x ε, ‖F y a‖ ≤ bound a :=
    hbound.mono fun a ha y hy => ha y (hball hy).1
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hsmall : ball x r ⊆ ball x ε := ball_subset_ball (half_le_self hε.le)
  have hnear (y : ι → ℂ) (hy : y ∈ ball x r) : ball y r ⊆ ball x ε := by
    intro w hw
    rw [mem_ball] at *
    calc
      dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
      _ < r + r := add_lt_add hw hy
      _ = ε := by dsimp [r]; ring
  refine ⟨ball x r, (fun a => (2 * bound a) / r),
    (fun y a => fderiv ℂ (F · a) y), ball_mem_nhds x hr, ?_, ?_,
    hderivmeas x hx, ?_, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact hmeas y hy
  · exact hboundInt.mono' (hmeas x hx)
      (hbnd.mono fun a ha => ha x (mem_ball_self hε))
  · filter_upwards [hhol, hbnd] with a ha hba
    intro y hy
    apply norm_fderiv_le_div_of_mapsTo_ball
      (ha.differentiableOn.mono ((hnear y hy).trans hsub)) ?_ hr
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc
      ‖F w a - F y a‖ ≤ ‖F w a‖ + ‖F y a‖ := norm_sub_le _ _
      _ ≤ bound a + bound a := add_le_add (hba w (hnear y hy hw)) (hba y (hsmall hy))
      _ = 2 * bound a := by ring
  · exact (hboundInt.const_mul 2).div_const r
  · filter_upwards [hhol] with a ha
    intro y hy
    exact (ha y (hsub (hsmall hy))).differentiableAt.hasFDerivAt
