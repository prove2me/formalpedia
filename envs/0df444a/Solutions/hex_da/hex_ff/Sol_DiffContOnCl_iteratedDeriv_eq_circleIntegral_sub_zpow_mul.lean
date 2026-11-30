-- Prove2me | solution 1 for DiffContOnCl.iteratedDeriv_eq_circleIntegral_sub_zpow_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:26.957795+00:00
-- url     : https://prove2.me/submissions/9526f7d9-dbc8-4c39-9ecd-471373a2092b

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Theorems.hex_66.hex_79.Thm_hasDerivAt_circleIntegral_sub_zpow_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Metric Filter Set
open scoped Topology
public section
noncomputable section
namespace DiffContOnCl
theorem _root_.solution
    {c : ℂ} {R : ℝ} {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball c R))
    (hR : 0 < R) (n : ℕ) {w : ℂ} (hw : w ∈ ball c R) :
    iteratedDeriv n f w = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, R), (s - w) ^ (-(n + 1 : ℤ)) * f s := by
  induction n generalizing w with
  | zero =>
    simpa [smul_eq_mul] using
      (hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw).symm
  | succ n ih =>
    have heq : (iteratedDeriv n f) =ᶠ[nhds w]
        (fun w => (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
          ∮ s in C(c, R), (s - w) ^ (-(n + 1 : ℤ)) * f s) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with v hv
      exact ih hv
    rw [iteratedDeriv_succ, heq.deriv_eq]
    rw [((hasDerivAt_circleIntegral_sub_zpow_mul hR.le hw
      (hf.continuousOn_ball.mono sphere_subset_closedBall) n).const_mul
      ((n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹)).deriv]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
end DiffContOnCl
