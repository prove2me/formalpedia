-- Prove2me | solution 1 for SublinearPauli.Fidelity.sublinear_fidelity_estimation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:40.300433+00:00
-- url     : https://prove2.me/submissions/7a6b6292-ea26-41c7-99bb-96031606ea0d

import Mathlib
import Theorems.hex_a9.hex_01.Thm_SublinearPauli_Fidelity_sublinear_shadow_norm
import Theorems.hex_b1.hex_87.Thm_SublinearPauli_Fidelity_estimator_unbiased
import Theorems.hex_ad.hex_84.Thm_SublinearPauli_Fidelity_born_law
import Theorems.hex_68.hex_2b.Thm_SublinearPauli_Fidelity_median_of_means_success
import Theorems.hex_47.hex_48.Thm_SublinearPauli_Fidelity_pauli_parseval
import Theorems.hex_4a.hex_e8.Thm_SublinearPauli_Fidelity_pauli_coefficient_constraints

open ClassicalShadow.Linear
open SublinearPauli.Fidelity

lemma mainAux_frobSq_eq {N : ℕ} (O : Op N) (hO : O.IsHermitian) :
    frobSq O = (O * O).trace.re := by
  unfold frobSq QAlgorithms.Papers.Independent.Advance50.P38.frobSq
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : O j i = (starRingEnd ℂ) (O i j) := by
    have := congrFun (congrFun hO i) j
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  rw [h, Complex.mul_conj]; simp

lemma mainAux_frobSq_le_one {N : ℕ} (ρ : Op N) (hρ : WildeQIT.IsDensityOperator ρ) :
    frobSq ρ ≤ 1 := by
  have hH : ρ.IsHermitian := hρ.1.1
  rw [mainAux_frobSq_eq ρ hH, ← pauli_parseval ρ ρ hH hH]
  have h2 := (pauli_coefficient_constraints ρ hρ).2
  have hnn : 0 ≤ ∑ Q : PauliString N, coeff ρ Q ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ∑ Q : PauliString N, coeff ρ Q * coeff ρ Q = ∑ Q : PauliString N, coeff ρ Q ^ 2 := by
    simp [sq]
  rw [this, ← Real.sq_sqrt hnn]
  nlinarith [Real.sqrt_nonneg (∑ Q : PauliString N, coeff ρ Q ^ 2)]

lemma mainAux_card_basis (N : ℕ) : (Fintype.card (PauliBasis N) : ℝ) = (3 : ℝ) ^ N := by
  have h3 : Fintype.card Axis = 3 := rfl
  simp [PauliBasis, h3]

lemma mainAux_rateA_pos (N : ℕ) : 0 < rateA N := by
  unfold rateA
  positivity

theorem solution (N : ℕ) (ρ σ : Op N)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ successProb ρ σ (blockSize N ε) (numBlocks δ) ε := by
  have hρH : ρ.IsHermitian := hρ.1.1
  have hσH : σ.IsHermitian := hσ.1.1
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ N := by positivity
  set Y : Record N → ℝ := fun r => (3 : ℝ) ^ N * overlapStat ρ r.1 r.2 with hYdef
  set μ : ℝ := (ρ * σ).trace.re with hμdef
  have hP0 : ∀ r, 0 ≤ recordProb σ r := fun r =>
    div_nonneg ((born_law σ hσ r.1).1 r.2) h3pos.le
  have hP1 : ∑ r, recordProb σ r = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [recordProb]
    have : ∀ B : PauliBasis N, ∑ x, bornProb σ B x / (3 : ℝ) ^ N = 1 / (3 : ℝ) ^ N := by
      intro B; rw [← Finset.sum_div, (born_law σ hσ B).2]
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mainAux_card_basis]
    field_simp
  have hμ : ∑ r, recordProb σ r * Y r = μ := by
    rw [Fintype.sum_prod_type, hμdef, ← estimator_unbiased ρ σ hρH hσH]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [recordProb, hYdef]
    field_simp
  have hsecond : ∑ r, recordProb σ r * Y r ^ 2 = (3 : ℝ) ^ N * biasedNorm σ ρ := by
    rw [Fintype.sum_prod_type, biasedNorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [recordProb, hYdef]
    field_simp
  have hbias : biasedNorm σ ρ ≤ rateA N / (3 : ℝ) ^ N := by
    obtain ⟨hG, hle⟩ := sublinear_shadow_norm ρ hρ.1
    have h1 : biasedNorm σ ρ ≤ shadowNormSq ρ / (3 : ℝ) ^ N := hG.2 ⟨σ, hσ, rfl⟩
    have h2 := mainAux_frobSq_le_one ρ hρ
    have h4 : 0 ≤ rateA N / (3 : ℝ) ^ N := by
      have := mainAux_rateA_pos N; positivity
    calc biasedNorm σ ρ ≤ shadowNormSq ρ / (3 : ℝ) ^ N := h1
      _ ≤ rateA N / (3 : ℝ) ^ N * frobSq ρ := hle
      _ ≤ rateA N / (3 : ℝ) ^ N * 1 := mul_le_mul_of_nonneg_left h2 h4
      _ = rateA N / (3 : ℝ) ^ N := mul_one _
  have hV : ∑ r, recordProb σ r * (Y r - μ) ^ 2 ≤ rateA N := by
    have hexp : ∑ r, recordProb σ r * (Y r - μ) ^ 2 =
        ∑ r, recordProb σ r * Y r ^ 2 - 2 * μ * ∑ r, recordProb σ r * Y r +
          μ ^ 2 * ∑ r, recordProb σ r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hexp, hμ, hP1, hsecond]
    have : (3 : ℝ) ^ N * biasedNorm σ ρ ≤ rateA N := by
      have := mul_le_mul_of_nonneg_left hbias h3pos.le
      rwa [mul_div_cancel₀ _ h3pos.ne'] at this
    nlinarith [sq_nonneg μ]
  have hb : 0 < blockSize N ε := by
    unfold blockSize
    apply Nat.ceil_pos.2
    have := mainAux_rateA_pos N
    positivity
  have hbV : 3 * rateA N ≤ (blockSize N ε : ℝ) * ε ^ 2 := by
    have hc : 3 * rateA N / ε ^ 2 ≤ (blockSize N ε : ℝ) := Nat.le_ceil _
    have hε2 : 0 < ε ^ 2 := by positivity
    rwa [div_le_iff₀ hε2] at hc
  have key := median_of_means_success (recordProb σ) hP0 hP1 Y μ (rateA N) ε δ hμ hV hε hδ0 hδ1
    (blockSize N ε) hb hbV
  refine le_of_le_of_eq key ?_
  unfold successProb
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hmed : (median fun i => 1 / (blockSize N ε : ℝ) * ∑ j, Y (ω i j)) = estimate ρ ω := by
    unfold estimate
    congr 1
    funext i
    unfold blockMean
    simp only [hYdef]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmed]
