-- Prove2me | solution 1 for mass_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:17.137534+00:00
-- url     : https://prove2.me/submissions/5ffa044c-956f-4c2b-8912-fdc8b8e91340

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2c.hex_03.Thm_test_mul_smooth


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (hw : WeightOK a A) {j : ℕ} {ψ : Fin j → ℂ → ℝ}
    (hψ : ∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1)) (c : Fin j → ℝ) :
    ∫ x in ball (0 : ℂ) 1, (a x ^ 2 * (∑ i, c i * ψ i x)) * (∑ i, c i * ψ i x) =
      ∑ i, ∑ l, c i * c l * gramM a ψ i l := by
  have hpt : ∀ x, (a x ^ 2 * (∑ i, c i * ψ i x)) * (∑ i, c i * ψ i x) =
      ∑ i, ∑ l, c i * c l * (a x ^ 2 * ψ i x * ψ l x) := by
    intro x
    rw [show ∀ S : ℝ, (a x ^ 2 * S) * S = a x ^ 2 * (S * S) from fun S => by ring,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ i l, IntegrableOn (fun x => a x ^ 2 * ψ i x * ψ l x) (ball (0 : ℂ) 1) :=
    fun i l => DiskNice.integrableOn_ball_of_continuousOn
      ((test_mul_smooth (hψ i) hw.smooth).1.continuous.mul (hψ l).1.continuous).continuousOn
  simp_rw [hpt]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]; rfl
