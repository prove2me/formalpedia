-- Prove2me | solution 1 for energy_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:59.896291+00:00
-- url     : https://prove2.me/submissions/c860af77-5e8f-42b5-bc4d-ba933a69903c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_9a.Thm_test_fderiv_continuous
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_23.hex_6a.Thm_gradInner_self


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {j : ℕ} {ψ : Fin j → ℂ → ℝ} (hψ : ∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1))
    (c : Fin j → ℝ) :
    ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ (fun y => ∑ i, c i * ψ i y) x‖ ^ 2 =
      ∑ i, ∑ l, c i * c l * gramE ψ i l := by
  have hD : ∀ x, fderiv ℝ (fun y => ∑ i, c i * ψ i y) x = ∑ i, c i • fderiv ℝ (ψ i) x := by
    intro x
    exact (HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i y => c i * ψ i y)
      (A' := fun i => c i • fderiv ℝ (ψ i) x) fun i _ =>
        (((hψ i).1.differentiable (by simp) x).hasFDerivAt.const_mul (c i))).fderiv
  have hpt : ∀ x, ‖fderiv ℝ (fun y => ∑ i, c i * ψ i y) x‖ ^ 2 =
      ∑ i, ∑ l, c i * c l * gradInner (fderiv ℝ (ψ i) x) (fderiv ℝ (ψ l) x) := by
    intro x
    rw [hD, ← gradInner_self]
    simp only [gradInner, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ i l, IntegrableOn (fun x => gradInner (fderiv ℝ (ψ i) x) (fderiv ℝ (ψ l) x))
      (ball (0 : ℂ) 1) := fun i l =>
    DiskNice.integrableOn_ball_of_continuousOn (by
      unfold gradInner
      have h1 := test_fderiv_continuous (hψ i)
      have h2 := test_fderiv_continuous (hψ l)
      exact (((h1.clm_apply continuous_const).mul (h2.clm_apply continuous_const)).add
        ((h1.clm_apply continuous_const).mul (h2.clm_apply continuous_const))).continuousOn)
  simp_rw [hpt]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]; rfl
