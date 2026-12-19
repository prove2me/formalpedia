-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_last_iterate_flow_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:17.603827+00:00
-- url     : https://prove2.me/submissions/c299b3b6-7b6f-496d-a1f5-b8d57ff64209

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive
import Theorems.hex_d9.hex_c7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate
import Theorems.hex_09.hex_50.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_last_iterate_residual_rate

namespace TLFAux

theorem arith (m R' D X' : ℝ) (hm : 1 ≤ m) (hR' : 0 ≤ R') (hD : 0 ≤ D) (hX' : 0 ≤ X')
    (hmR : m * R' ≤ 2 * D) (hX2 : X' ^ 2 ≤ R' * (2 * D + 2 * X')) : m * X' ^ 2 ≤ 24 * D ^ 2 := by
  have hRD : R' ≤ 2 * D := by
    have : R' ≤ m * R' := le_mul_of_one_le_left hR' hm
    linarith
  have hb : X' ^ 2 ≤ 2 * D * (2 * D + 2 * X') := by
    have := mul_le_mul_of_nonneg_right hRD (by linarith : (0 : ℝ) ≤ 2 * D + 2 * X')
    linarith
  have hXb : X' ≤ 5 * D := by nlinarith
  have h1 : m * X' ^ 2 ≤ m * R' * (2 * D + 2 * X') := by
    have := mul_le_mul_of_nonneg_left hX2 (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h2 : m * R' * (2 * D + 2 * X') ≤ 2 * D * (2 * D + 2 * X') :=
    mul_le_mul_of_nonneg_right hmR (by linarith)
  nlinarith

end TLFAux

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * (α * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ^ 2 ≤
      24 * (∑ j, (lam 0 j - ls j) ^ 2) ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  intro n
  set D0 := ∑ j, (lam 0 j - ls j) ^ 2 with hD0
  have hD00 : 0 ≤ D0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Fejér monotonicity: the co-coercive linear rate with κ = 0
  have hfej : ∑ j, (lam (n + 1) j - ls j) ^ 2 ≤ D0 := by
    have hκ0 : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
        ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
          Inst.totalExt (Inst.constExt g) j xstar) ≤ -(0 * ∑ j, (l j - ls j) ^ 2) := by
      intro l hl
      have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar
        (hxs l hl)).1
      have : 0 ≤ μ * ∑ ip, (xs l ip - xstar ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [zero_mul, neg_zero]
      linarith
    have h := section_7_multi_pollutant_trial_and_error_cocoercive_linear_rate N τ μ hμ hsm g B xs hxs
      ls hls xstar hxstar hB hcs 0 hκ0 α hα (by linarith) hαC lam h0 hstep (n + 1)
    simpa using h
  -- last-iterate residual rate
  have hres := section_7_multi_pollutant_trial_and_error_last_iterate_residual_rate N τ μ hμ hsm g B xs
    hxs ls hls xstar hxstar hB hcs α hα hαC lam h0 hstep n
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set l := lam n with hl
  set a := lam (n + 1) with ha
  set dG : J → ℝ := fun j => Gt j (xs l) - Gt j xstar with hdG
  set P := -∑ j, (l j - ls j) * dG j with hP
  set Q := ∑ j, dG j ^ 2 with hQ
  set E := ∑ ip, (xs l ip - xstar ip) ^ 2 with hE
  set R := ∑ j, (a j - l j) ^ 2 with hR
  set A := ∑ j, (a j - ls j) ^ 2 with hA
  have hxl := hxs l (hnn n)
  have hPE : μ * E ≤ P :=
    (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hμ.le hE0) hPE
  have hcoc : μ * Q ≤ C * P :=
    lemma_4_1_emission_cocoercive N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl
  have hαQ : α ^ 2 * Q ≤ α * P := by
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (C * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h2 : α ^ 2 * (C * P) ≤ α * (μ * P) := by
      have : α * C * P ≤ μ * P := mul_le_mul_of_nonneg_right hαC hP0
      nlinarith
    have h3 : μ * (α ^ 2 * Q) ≤ μ * (α * P) := by nlinarith
    exact le_of_mul_le_mul_left h3 hμ
  -- projection inequality combined with the equilibrium conditions, per coordinate
  have hvi : ∀ j, α * (dG j * (ls j - a j)) ≤ (a j - l j) * (ls j - a j) := by
    intro j
    have hstepj : a j = max 0 (l j + α * (Gt j (xs l) - B j)) := hstep n j
    have hFs : Gt j xstar - B j ≤ 0 := by simp only [hGt]; linarith [hB j]
    have hcsj : ls j * (Gt j xstar - B j) = 0 := by
      have := hcs j; simp only [hGt]; linarith
    have ha0 : 0 ≤ a j := hnn (n + 1) j
    -- projection: (l + αF - a)(s - a) ≤ 0
    have hpr : (l j + α * (Gt j (xs l) - B j) - a j) * (ls j - a j) ≤ 0 := by
      rcases le_total 0 (l j + α * (Gt j (xs l) - B j)) with h | h
      · rw [hstepj, max_eq_right h, sub_self, zero_mul]
      · rw [hstepj, max_eq_left h, sub_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg h (hls j)
    -- equilibrium: F*(a - s) ≤ 0
    have heq : (Gt j xstar - B j) * (a j - ls j) ≤ 0 := by
      have : (Gt j xstar - B j) * a j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hFs ha0
      nlinarith
    have hd : dG j = (Gt j (xs l) - B j) - (Gt j xstar - B j) := by simp only [hdG]; ring
    rw [hd]
    nlinarith
  -- X := α P ≤ Σ r_j z_j with z = s - a + α dG
  have hX : α * P ≤ ∑ j, (a j - l j) * ((ls j - a j) + α * dG j) := by
    have hsplit : α * P = ∑ j, α * (dG j * (ls j - a j)) + α * ∑ j, (a j - l j) * dG j := by
      simp only [hP, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hvi j
    have h2 : ∑ j, (a j - l j) * ((ls j - a j) + α * dG j) =
        ∑ j, (a j - l j) * (ls j - a j) + α * ∑ j, (a j - l j) * dG j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- Cauchy–Schwarz
  have hcs2 : (∑ j, (a j - l j) * ((ls j - a j) + α * dG j)) ^ 2 ≤
      R * ∑ j, ((ls j - a j) + α * dG j) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hz : ∑ j, ((ls j - a j) + α * dG j) ^ 2 ≤ 2 * A + 2 * (α ^ 2 * Q) := by
    have key : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
      nlinarith [sq_nonneg (p - q)]
    have : ∀ j, ((ls j - a j) + α * dG j) ^ 2 ≤ 2 * (a j - ls j) ^ 2 + 2 * α ^ 2 * dG j ^ 2 := by
      intro j
      have h1 := key (ls j - a j) (α * dG j)
      have h2 : (ls j - a j) ^ 2 = (a j - ls j) ^ 2 := by ring
      have h3 : (α * dG j) ^ 2 = α ^ 2 * dG j ^ 2 := by ring
      linarith
    calc _ ≤ ∑ j, (2 * (a j - ls j) ^ 2 + 2 * α ^ 2 * dG j ^ 2) := Finset.sum_le_sum fun j _ => this j
      _ = 2 * A + 2 * (α ^ 2 * Q) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : A ≤ D0 := hfej
  set X := α * P with hXdef
  have hX0 : 0 ≤ X := mul_nonneg hα.le hP0
  have hX2 : X ^ 2 ≤ R * (2 * D0 + 2 * X) := by
    have h1 : X ^ 2 ≤ (∑ j, (a j - l j) * ((ls j - a j) + α * dG j)) ^ 2 :=
      pow_le_pow_left₀ hX0 hX 2
    have h2 : R * ∑ j, ((ls j - a j) + α * dG j) ^ 2 ≤ R * (2 * D0 + 2 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) hR0
    linarith
  have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hmX : ((n : ℝ) + 1) * X ^ 2 ≤ 24 * D0 ^ 2 :=
    TLFAux.arith ((n : ℝ) + 1) R D0 X hm1 hR0 hD00 hX0 hres hX2
  have hEX : α * μ * E ≤ X := by
    have := mul_le_mul_of_nonneg_left hPE hα.le
    rw [hXdef]; linarith
  have hEX0 : 0 ≤ α * μ * E := mul_nonneg (mul_nonneg hα.le hμ.le) hE0
  have hsq : (α * μ * E) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hEX0 hEX 2
  have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
  linarith
