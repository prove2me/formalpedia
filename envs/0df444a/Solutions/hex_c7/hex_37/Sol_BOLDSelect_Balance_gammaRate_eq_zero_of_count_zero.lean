-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_eq_zero_of_count_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:46:44.46978+00:00
-- url     : https://prove2.me/submissions/37c1ec2b-843d-41bb-8a27-f5c76ab5a6ac

import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_9d.hex_e8.Thm_BOLDSelect_Balance_rateI_differentiableAt_of_mem_effDom
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x z : Fin M) (hx : θ x ∈ Θ x) (hz : θ z ∈ Θ z) (hNz : N z = 0) :
    gammaRate Fam N θ x z = 0 := by
  classical
  have hint := hΘ.2.1 x (θ x) hx
  have hself : rateI Fam x (θ x) (θ x) = 0 :=
    rateI_self_eq_zero Fam x (θ x) (hFam x _) hint.1 hint.2
  unfold gammaRate
  rw [hNz, Nat.cast_zero, zero_mul, add_zero]
  by_cases hNx : N x = 0
  · rw [hNx, Nat.cast_zero, zero_mul]
  suffices h : rateE Fam x (root Fam N θ x z) (θ x) = 0 by rw [h, mul_zero]
  unfold root
  split_ifs with h
  · obtain ⟨hu, heq⟩ := h.choose_spec
    generalize h.choose = u at hu heq ⊢
    rw [hNz, Nat.cast_zero, zero_mul, add_zero, mul_eq_zero] at heq
    have hD : rateD Fam x u (θ x) = 0 := heq.resolve_left (by exact_mod_cast hNx)
    set f : ℝ → ℝ := fun v => (rateI Fam x v (θ x)).toReal with hf
    have hfin : ∀ v ∈ uIcc (θ x) (θ z), rateI Fam x v (θ x) ≠ ⊤ := fun v hv =>
      interior_subset (s := {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤})
        (hΘ.2.2 x z (θ x) hx (θ z) hz v hv)
    have hconv := rateI_toReal_convexOn Fam x (θ x) (hFam x _) (uIcc (θ x) (θ z))
      (convex_uIcc _ _) hfin
    have hdiff : DifferentiableAt ℝ f u :=
      rateI_differentiableAt_of_mem_effDom Fam x u (θ x) (hFam x _)
        (hΘ.2.2 x z (θ x) hx (θ z) hz u hu)
    have hderiv : deriv f u = 0 := hD
    have hθmem : θ x ∈ uIcc (θ x) (θ z) := left_mem_uIcc
    have hf0 : f (θ x) = 0 := by simp only [hf, hself, EReal.toReal_zero]
    have hfu : f u ≤ 0 := by
      rcases lt_trichotomy u (θ x) with hlt | heq' | hgt
      · have h1 := hconv.deriv_le_slope hu hθmem hlt hdiff
        rw [hderiv, slope_def_field, hself, EReal.toReal_zero] at h1
        show (rateI Fam x u (θ x)).toReal ≤ 0
        have hpos : 0 < θ x - u := by linarith
        have := (div_nonneg_iff.1 h1)
        rcases this with ⟨h2, -⟩ | ⟨-, h3⟩
        · linarith
        · linarith
      · rw [heq', hf0]
      · have h1 := hconv.slope_le_deriv hθmem hu hgt hdiff
        rw [hderiv, slope_def_field, hself, EReal.toReal_zero] at h1
        show (rateI Fam x u (θ x)).toReal ≤ 0
        have hpos : 0 < u - θ x := by linarith
        rw [div_le_iff₀ hpos] at h1
        linarith
    have hnn := rateI_nonneg Fam x u (θ x) (hFam x _)
    have hne_top := hfin u hu
    have hne_bot : rateI Fam x u (θ x) ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hnn
    unfold rateE
    rw [EReal.toENNReal_eq_zero_iff, ← EReal.coe_toReal hne_top hne_bot]
    exact_mod_cast hfu
  · unfold rateE
    rw [hself]; simp
