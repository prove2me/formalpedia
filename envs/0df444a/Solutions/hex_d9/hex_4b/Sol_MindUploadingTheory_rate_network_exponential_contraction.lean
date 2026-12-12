-- Prove2me | solution 1 for MindUploadingTheory.rate_network_exponential_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:05:46.841554+00:00
-- url     : https://prove2.me/submissions/371d01e4-6b7c-4697-bad0-52216bcffbe6

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_78.hex_41.Def_MUT_RateNetwork
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private noncomputable def rateAct {n : ℕ} (W : Fin n → Fin n → ℝ)
    (b : Fin n → ℝ) (σ : ℝ → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  σ ((∑ j, W i j * x j) + b i)

private theorem rateAct_bound {n : ℕ} (L ρ : ℝ) (hL : 0 ≤ L) (hρ : 0 ≤ ρ)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (σ : ℝ → ℝ)
    (hLip : ∀ s t, |σ s - σ t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ ρ) (x y : Fin n → ℝ) :
    ‖rateAct W b σ x - rateAct W b σ y‖ ≤ ρ * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hρ (norm_nonneg _))).mpr
  intro i
  have hdiff : ((∑ j, W i j * x j) + b i) - ((∑ j, W i j * y j) + b i) =
      ∑ j, W i j * (x j - y j) := by
    calc
      _ = (∑ j, W i j * x j) - (∑ j, W i j * y j) := by ring
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h := hLip ((∑ j, W i j * x j) + b i) ((∑ j, W i j * y j) + b i)
  rw [hdiff] at h
  have hsum : |∑ j, W i j * (x j - y j)| ≤ (∑ j, |W i j|) * ‖x-y‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) j
  rw [Real.norm_eq_abs, Pi.sub_apply]
  apply h.trans
  calc
    _ ≤ L * ((∑ j, |W i j|) * ‖x-y‖) := mul_le_mul_of_nonneg_left hsum hL
    _ = (L * (∑ j, |W i j|)) * ‖x-y‖ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrows i) (norm_nonneg _)

theorem solution (n : ℕ)
    (tau L rho : ℝ) (htau : 0 < tau) (hL : 0 ≤ L)
    (hrho : 0 ≤ rho ∧ rho < 1)
    (W : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (sigma : ℝ → ℝ)
    (hLip : ∀ s t, |sigma s - sigma t| ≤ L * |s-t|)
    (hrows : ∀ i, L * (∑ j, |W i j|) ≤ rho)
    (x y : ℝ → Fin n → ℝ)
    (hx : IsRateTrajectory tau W b sigma x)
    (hy : IsRateTrajectory tau W b sigma y) :
    ∀ t, 0 ≤ t →
      ‖x t - y t‖ ≤ Real.exp (-((1-rho)/tau)*t) * ‖x 0 - y 0‖ := by
  let F (t : ℝ) := Real.exp (t / tau) • (x t - y t)
  let G (t : ℝ) := (Real.exp (t / tau) / tau) • (rateAct W b sigma (x t) - rateAct W b sigma (y t))
  have hF : Continuous F := (Real.continuous_exp.comp
    (continuous_id.div_const tau)).smul (hx.1.sub hy.1)
  have hD (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (G t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hE := ((hasDerivAt_id t).div_const tau).exp
    have h := hE.mul ((hx.2 t ht i).sub (hy.2 t ht i))
    convert h using 1
    all_goals first
    | rfl
    | (try simp only [G, Function.id_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, rateVector, rateAct])
      <;> field_simp [htau.ne'] <;> ring
  have hFval (t : ℝ) : ‖F t‖ = Real.exp (t/tau) * ‖x t - y t‖ := by
    rw [show F t = Real.exp (t/tau) • (x t-y t) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  have hGval (t : ℝ) :
      ‖G t‖ = (Real.exp (t/tau) / tau) * ‖rateAct W b sigma (x t) - rateAct W b sigma (y t)‖ := by
    rw [show G t = (Real.exp (t/tau) / tau) •
      (rateAct W b sigma (x t) - rateAct W b sigma (y t)) from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le htau.le)]
  have hB (t : ℝ) : ‖G t‖ ≤ (rho/tau) * ‖F t‖ + 0 := by
    rw [hGval, hFval, add_zero]
    calc
      _ ≤ (Real.exp (t/tau) / tau) * (rho * ‖x t-y t‖) :=
        mul_le_mul_of_nonneg_left (rateAct_bound L rho hL hrho.1 W b sigma hLip hrows _ _)
          (div_nonneg (Real.exp_pos _).le htau.le)
      _ = _ := by ring
  have hzero : ‖F 0‖ ≤ ‖x 0-y 0‖ := by rw [hFval]; simp
  intro t ht
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (f := F) (f' := G)
    (a := 0) (b := t) (K := rho / tau) (ε := 0)
    hF.continuousOn (fun s hs => (hD s hs.1).hasDerivWithinAt) hzero
    (fun s _ => hB s) t ⟨ht, le_rfl⟩
  rw [hFval, gronwallBound_ε0, sub_zero] at H
  have H' : ‖x t - y t‖ ≤
      (‖x 0 - y 0‖ * Real.exp ((rho/tau)*t)) / Real.exp (t/tau) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using H)
  refine H'.trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub, mul_comm]
  congr 2
  ring
