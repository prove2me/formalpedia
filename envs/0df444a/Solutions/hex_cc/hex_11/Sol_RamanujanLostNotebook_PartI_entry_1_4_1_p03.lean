-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_4_1_p03
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:49:30.018421+00:00
-- url     : https://prove2.me/submissions/ff76d765-2d52-4f07-8ddc-6d575f1a39ba

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
import Definitions.hex_90.hex_18.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtR
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Definitions.hex_4c.hex_2b.Def_RNotes_P2M_PartI_entry_1_4_1_sqrt_aux
import Definitions.hex_15.hex_98.Def_RNotes_P2M_PartI_entry_1_4_1_orbit
import Mathlib

set_option linter.all false
set_option linter.deprecated false

open Filter
open RNotes
open RNotes.P2M.PartI.Lemma124
open scoped Topology

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_4_1_p03`

Title: Factorization with alpha, power 5.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.4.1, p. 22, eq. (1.4.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
/-- Absolute summability of the deviations of the quadratic factors from one. -/
private theorem entry141_quadratic_deviation_summable
    (q c : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖) := by
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  apply (hs.mul_left (‖c‖ + 1)).of_norm_bounded
  intro n
  have hp : ‖q‖ ^ (2 * (n + 1)) ≤ ‖q‖ ^ (n + 1) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  calc
    ‖‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖‖ =
        ‖c * q ^ (n + 1) + q ^ (2 * (n + 1))‖ := by simp
    _ ≤ ‖c * q ^ (n + 1)‖ + ‖q ^ (2 * (n + 1))‖ := norm_add_le _ _
    _ = ‖c‖ * ‖q‖ ^ (n + 1) + ‖q‖ ^ (2 * (n + 1)) := by
      rw [norm_mul, norm_pow, norm_pow]
    _ ≤ ‖c‖ * ‖q‖ ^ (n + 1) + ‖q‖ ^ (n + 1) := add_le_add_right hp _
    _ = (‖c‖ + 1) * ‖q‖ ^ (n + 1) := by ring

/-- The positive-exponent quadratic product converges on the open disk. -/
private theorem entry141_quadratic_multipliable
    (q c : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ =>
      1 + c * q ^ (1 + 1 * n) + q ^ (2 * (1 + 1 * n))) := by
  have hs := entry141_quadratic_deviation_summable q c hq
  have hm := multipliable_one_add_of_summable hs
  apply hm.congr
  intro n
  have he : 1 + 1 * n = n + 1 := by omega
  rw [he]
  ring

/-- The second convergence assertion in the entry, without its value identity. -/
private theorem entry141_p03_quadratic_converges
    (t : ℂ) (ht : t.re < 0) :
    Multipliable (fun n : ℕ =>
      1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) *
        (Complex.exp t) ^ (1 + 1 * n) +
        (Complex.exp t) ^ (2 * (1 + 1 * n))) := by
  have hq : ‖Complex.exp t‖ < 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  exact entry141_quadratic_multipliable
    (Complex.exp t) (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) hq


/-- A crude quantitative bound for the reciprocal fifth power near one. -/
private lemma norm_one_div_one_add_pow_five_sub_one_le (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ‖1 / (1 + w) ^ 5 - 1‖ ≤ 500 * ‖w‖ := by
  have h1w : (1:ℝ)/2 ≤ ‖1 + w‖ := by
    have h : (1:ℝ) ≤ ‖1 + w‖ + ‖w‖ := by
      have h2 := norm_sub_le (1 + w) w
      simpa using h2
    linarith
  have hpow : (1:ℝ)/32 ≤ ‖(1+w)^5‖ := by
    rw [norm_pow]
    have h3 : ((1:ℝ)/2)^5 ≤ ‖1+w‖^5 := pow_le_pow_left₀ (by norm_num) h1w 5
    norm_num at h3 ⊢
    exact h3
  have hnum : ‖1 - (1+w)^5‖ ≤ 14 * ‖w‖ := by
    have hexp : (1:ℂ) - (1+w)^5 = -w * (5 + 10*w + 10*w^2 + 5*w^3 + w^4) := by ring
    rw [hexp, norm_mul, norm_neg]
    have hpoly : ‖5 + 10*w + 10*w^2 + 5*w^3 + w^4‖ ≤ 14 := by
      have htri : ‖5 + 10*w + 10*w^2 + 5*w^3 + w^4‖
          ≤ 5 + 10*‖w‖ + 10*‖w‖^2 + 5*‖w‖^3 + ‖w‖^4 := by
        have e2 : ‖(10:ℂ)*w‖ = 10*‖w‖ := by simp [norm_mul]
        have e3 : ‖(10:ℂ)*w^2‖ = 10*‖w‖^2 := by simp [norm_mul, norm_pow]
        have e4 : ‖(5:ℂ)*w^3‖ = 5*‖w‖^3 := by simp [norm_mul, norm_pow]
        have h1 := norm_add_le (5:ℂ) (10*w)
        have h2 := norm_add_le (5 + 10*w) (10*w^2)
        have h3 := norm_add_le (5 + 10*w + 10*w^2) (5*w^3)
        have h4 := norm_add_le (5 + 10*w + 10*w^2 + 5*w^3) (w^4)
        have e5 : ‖(5:ℂ)‖ = 5 := by norm_num
        have e6 : ‖w^4‖ = ‖w‖^4 := by simp [norm_pow]
        nlinarith
      have hw2 : ‖w‖^2 ≤ (1/2)*‖w‖ := by nlinarith [norm_nonneg w, hw]
      have hw3 : ‖w‖^3 ≤ (1/4)*‖w‖ := by nlinarith [norm_nonneg w, hw, sq_nonneg ‖w‖]
      have hw4 : ‖w‖^4 ≤ (1/8)*‖w‖ := by nlinarith [norm_nonneg w, hw, sq_nonneg ‖w‖, pow_nonneg (norm_nonneg w) 3]
      nlinarith
    calc
      ‖w‖ * ‖5 + 10*w + 10*w^2 + 5*w^3 + w^4‖ ≤ ‖w‖ * 14 :=
        mul_le_mul_of_nonneg_left hpoly (norm_nonneg w)
      _ = 14 * ‖w‖ := by ring
  have hne : (1+w)^5 ≠ 0 := by
    have : 1 + w ≠ 0 := by
      intro h
      have hzero : ‖1+w‖ = 0 := by simp [h]
      linarith
    exact pow_ne_zero 5 this
  have hrewrite : 1 / (1+w)^5 - 1 = (1 - (1+w)^5) / (1+w)^5 := by
    rw [eq_div_iff hne]
    rw [sub_mul, div_mul_cancel₀ 1 hne, one_mul]
  rw [hrewrite, norm_div, div_le_iff₀]
  · nlinarith [hnum, hpow, norm_nonneg w]
  · positivity


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    Multipliable (fun n : ℕ => 1 / (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t)) ^ (1 + 1 * n) + (Complex.exp (t)) ^ (2 * (1 + 1 * n))) ^ 5) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t)) ^ (1 + 1 * n) + (Complex.exp (t)) ^ (2 * (1 + 1 * n)))) ∧
    ((((1 / (ch1SqrtR (t))) ^ 5) - (((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (ch1SqrtR (t))) ^ 5)) = ((((Complex.exp ((((-t) * 5) / 10))) * (ch1SqrtPoch ((Complex.exp (t))) ((Complex.exp (t))))) / (ch1SqrtPoch (((Complex.exp (t)) ^ 5)) (((Complex.exp (t)) ^ 5)))) / ((ch1QuadraticProduct ((Complex.exp (t))) ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) (1) (1)) ^ 5)))) := by
  have hquad : Multipliable (fun n : ℕ => (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t)) ^ (1 + 1 * n) + (Complex.exp (t)) ^ (2 * (1 + 1 * n)))) :=
    entry141_p03_quadratic_converges t ht
  have hrecip : Multipliable (fun n : ℕ => 1 / (1 + (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (Complex.exp (t)) ^ (1 + 1 * n) + (Complex.exp (t)) ^ (2 * (1 + 1 * n))) ^ 5) := by
    have hq : ‖Complex.exp t‖ < 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_lt_one_iff.mpr ht
    let q : ℂ := Complex.exp t
    let α : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)
    let w : ℕ → ℂ := fun n => α * q ^ (n + 1) + q ^ (2 * (n + 1))
    have hw : Summable (fun n => ‖w n‖) := by
      dsimp only [w, α, q]
      exact entry141_quadratic_deviation_summable (Complex.exp t) (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) hq
    have hq0 : ‖q‖ < 1 := by dsimp only [q]; exact hq
    have hqpow : Tendsto (fun n : ℕ => q ^ (n+1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq0
      have h2 : Tendsto (fun n : ℕ => q ^ n * q) atTop (𝓝 (0 * q)) :=
        h1.mul tendsto_const_nhds
      simpa [pow_succ] using h2
    have hq2pow : Tendsto (fun n : ℕ => q ^ (2*(n+1))) atTop (𝓝 0) := by
      have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]
        nlinarith [norm_nonneg q, hq0]
      have h1 : Tendsto (fun n : ℕ => (q ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2
      have h2 : Tendsto (fun n : ℕ => (q ^ 2) ^ n * q ^ 2) atTop (𝓝 (0 * q ^ 2)) :=
        h1.mul tendsto_const_nhds
      simpa [pow_succ, pow_mul] using h2
    have hw0 : Tendsto (fun n : ℕ => w n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => α * q ^ (n+1)) atTop (𝓝 (α * 0)) :=
        tendsto_const_nhds.mul hqpow
      have h3 := h1.add hq2pow
      simpa [w] using h3
    have hsmall : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ 1/2 := by
      have hnorm : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero] using
          continuous_norm.continuousAt.tendsto.comp hw0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm) (1/2) (by norm_num)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hlt : ‖w n‖ < 1/2 := by
        have hlt' := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt'
      exact le_of_lt hlt
    have hbound : ∀ᶠ n : ℕ in atTop, ‖‖1 / (1 + w n) ^ 5 - 1‖‖ ≤ 500 * ‖w n‖ := by
      filter_upwards [hsmall] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact norm_one_div_one_add_pow_five_sub_one_le (w n) hn
    have hsum : Summable (fun n => ‖1 / (1 + w n) ^ 5 - 1‖) :=
      (hw.mul_left 500).of_norm_bounded_eventually_nat hbound
    have hm : Multipliable (fun n => 1 + (1 / (1 + w n) ^ 5 - 1)) :=
      multipliable_one_add_of_summable hsum
    apply hm.congr
    intro n
    dsimp only [w, α, q]
    have he1 : 1 + 1 * n = n + 1 := by omega
    rw [he1]
    ring
  refine ⟨hrecip, hquad, ?_⟩
  -- Step 0: name the quantities.
  let q : ℂ := Complex.exp t
  let α : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)
  let S1 : ℂ := ch1SqrtPoch (q^1) (q^5)
  let S2 : ℂ := ch1SqrtPoch (q^2) (q^5)
  let S3 : ℂ := ch1SqrtPoch (q^3) (q^5)
  let S4 : ℂ := ch1SqrtPoch (q^4) (q^5)
  let P : ℂ := ch1SqrtPoch q q
  let P5 : ℂ := ch1SqrtPoch (q^5) (q^5)
  let Qa : ℂ := ch1QuadraticProduct q α 1 1
  let Qb : ℂ := ch1QuadraticProduct q beta 1 1
  let E : ℂ := RNotes.eulerFunction q
  let E5 : ℂ := RNotes.eulerFunction (q^5)
  let M : ℂ := E / E5
  let A1 : ℂ := RNotes.qPochhammerInfinity (q^1) (q^5)
  let A2 : ℂ := RNotes.qPochhammerInfinity (q^2) (q^5)
  let A3 : ℂ := RNotes.qPochhammerInfinity (q^3) (q^5)
  let A4 : ℂ := RNotes.qPochhammerInfinity (q^4) (q^5)
  let D : ℂ := RNotes.ramanujanTheta (-(q^2)) (-(q^3))
  let U : ℂ := A1 * A4 / (A2 * A3)
  let W : ℂ := S1 * S4 / (S2 * S3)
  let s : ℂ := ch1SqrtR t
  have hq : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hq1 : ‖q^1‖ < 1 := by simpa using hq
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q^4‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5 : ‖q^5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  -- Step A: the coherent root of R is the exponential prefactor times S1*S4/(S2*S3).
  have hs : s = Complex.exp (t/10) * W := by
    have e2 : Complex.exp (2 * t) = (Complex.exp t)^2 := Complex.exp_nat_mul t 2
    have e3 : Complex.exp (3 * t) = (Complex.exp t)^3 := Complex.exp_nat_mul t 3
    have e4 : Complex.exp (4 * t) = (Complex.exp t)^4 := Complex.exp_nat_mul t 4
    have e5 : Complex.exp (5 * t) = (Complex.exp t)^5 := Complex.exp_nat_mul t 5
    dsimp only [s, W, S1, S2, S3, S4, q]
    rw [ch1SqrtR, e2, e3, e4, e5]
    ring
  -- Step B: the factorwise square roots square to the q-products.
  have hS1 : S1^2 = A1 := by
    dsimp only [S1, A1]
    exact ch1SqrtPoch_sq (q^1) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^1) (q^5) hq1 hq5 n)
  have hS2 : S2^2 = A2 := by
    dsimp only [S2, A2]
    exact ch1SqrtPoch_sq (q^2) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^2) (q^5) hq2 hq5 n)
  have hS3 : S3^2 = A3 := by
    dsimp only [S3, A3]
    exact ch1SqrtPoch_sq (q^3) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^3) (q^5) hq3 hq5 n)
  have hS4 : S4^2 = A4 := by
    dsimp only [S4, A4]
    exact ch1SqrtPoch_sq (q^4) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^4) (q^5) hq4 hq5 n)
  have hP : P^2 = E := by
    dsimp only [P, E]
    rw [RNotes.eulerFunction]
    exact ch1SqrtPoch_sq q q hq (fun n => one_sub_mul_pow_re_pos q q hq hq n)
  have hP5 : P5^2 = E5 := by
    dsimp only [P5, E5]
    rw [RNotes.eulerFunction]
    exact ch1SqrtPoch_sq (q^5) (q^5) hq5
      (fun n => one_sub_mul_pow_re_pos (q^5) (q^5) hq5 hq5 n)
  have hP_eq : P = S1 * S2 * S3 * S4 * P5 := by
    have hdis := ch1SqrtPoch_p_dissection q q hq hq
    dsimp only [P, S1, S2, S3, S4, P5]
    rw [hdis, Fin.prod_univ_five]
    have e0 : q * q^(↑(0:Fin 5) : ℕ) = q^1 := by change q * q^0 = q^1; simp
    have e1 : q * q^(↑(1:Fin 5) : ℕ) = q^2 := by change q * q^1 = q^2; ring
    have e2 : q * q^(↑(2:Fin 5) : ℕ) = q^3 := by change q * q^2 = q^3; ring
    have e3 : q * q^(↑(3:Fin 5) : ℕ) = q^4 := by change q * q^3 = q^4; ring
    have e4 : q * q^(↑(4:Fin 5) : ℕ) = q^5 := by change q * q^4 = q^5; ring
    rw [e0, e1, e2, e3, e4]
  have hWU : W^2 = U := by
    dsimp only [W, U]
    rw [div_pow, mul_pow, mul_pow, hS1, hS2, hS3, hS4]
  -- Nonvanishing and theta-product evaluations.
  have hq0 : q ≠ 0 := by
    dsimp only [q]; exact Complex.exp_ne_zero _
  have hA1 : A1 ≠ 0 := by
    dsimp only [A1]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^1) (q^5) hq1 hq5
  have hA2 : A2 ≠ 0 := by
    dsimp only [A2]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^2) (q^5) hq2 hq5
  have hA3 : A3 ≠ 0 := by
    dsimp only [A3]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^3) (q^5) hq3 hq5
  have hA4 : A4 ≠ 0 := by
    dsimp only [A4]; exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^4) (q^5) hq4 hq5
  have hE5 : E5 ≠ 0 := by
    dsimp only [E5]; rw [RNotes.eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^5) (q^5) hq5 hq5
  have hD1 : ramanujanTheta (-(q^1)) (-(q^4)) = A1 * A4 * E5 := by
    have h := theta_product_q q hq hq0 1 (by norm_num)
    rw [h]
  have hD2 : ramanujanTheta (-(q^2)) (-(q^3)) = A2 * A3 * E5 := by
    have h := theta_product_q q hq hq0 2 (by norm_num)
    rw [h]
  have hDne : D ≠ 0 := by
    dsimp only [D]
    rw [hD2]
    exact mul_ne_zero (mul_ne_zero hA2 hA3) hE5
  have hUD : U * D = ramanujanTheta (-(q^1)) (-(q^4)) := by
    dsimp only [U, D]
    rw [hD2, hD1]
    field_simp [hA2, hA3]
  have hE : E = M * E5 := by
    dsimp only [M]
    exact (div_mul_cancel₀ E hE5).symm
  have hD : D = S2^2 * S3^2 * E5 := by
    dsimp only [D]
    rw [hD2, ← hS2, ← hS3]
  have hM : M = (S1 * S2 * S3 * S4)^2 := by
    have hP5ne : P5 ≠ 0 := by
      intro h
      have h0 : P5^2 = 0 := by rw [h]; ring
      rw [hP5] at h0
      exact hE5 h0
    dsimp only [M]
    rw [← hP, ← hP5, ← div_pow, hP_eq]
    rw [show S1 * S2 * S3 * S4 * P5 / P5 = S1 * S2 * S3 * S4 by
      exact mul_div_cancel_right₀ (S1 * S2 * S3 * S4) hP5ne]
  have hPne : P ≠ 0 := by
    intro h
    have h0 : P^2 = 0 := by rw [h]; ring
    rw [hP] at h0
    dsimp only [E] at h0
    rw [RNotes.eulerFunction] at h0
    exact (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq) h0
  have hEne : E ≠ 0 := by
    intro h
    have h0 : P^2 = 0 := by rw [hP, h]
    exact (pow_ne_zero 2 hPne) h0
  have hQaQb : Qa * Qb = 1 / M := by
    have h : E * Qa * Qb = E5 := E_Qa_Qb q hq
    have hMne : M ≠ 0 := by
      intro hz
      have h0 : E = 0 := by rw [hE, hz, zero_mul]
      exact hEne h0
    have h2 : M * Qa * Qb = 1 := by
      rw [hE] at h
      have h' := congrArg (fun z : ℂ => z / E5) h
      field_simp [hE5] at h'
      ring_nf at h'
      exact h'
    rw [eq_div_iff hMne]
    rw [mul_comm (Qa * Qb) M, ← mul_assoc]
    exact h2
  -- Step B: rotate x -> zeta^j x and multiply.
  have hx : ‖Complex.exp (t/5)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp
    linarith
  have hx0 : Complex.exp (t/5) ≠ 0 := Complex.exp_ne_zero _
  have hx5 : (Complex.exp (t/5))^5 = q := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hAgen : ∀ x : ℂ, ‖x‖ < 1 → x^5 = q → x ≠ 0 →
      1 - α * x * U = ch1QuadraticProduct x beta 1 1 * RNotes.eulerFunction x / D := by
    intro x hx' hxq hx0'
    rw [show α = alpha from rfl]
    have hdisc := theta_dissection_alpha_x x hx' hx0'
    rw [hxq] at hdisc
    have hUD' : U * ramanujanTheta (-(q^2)) (-(q^3)) = ramanujanTheta (-(q^1)) (-(q^4)) := hUD
    rw [eq_div_iff hDne]
    dsimp only [D]
    rw [← hdisc]
    rw [sub_mul, one_mul]
    rw [show alpha * x * U * ramanujanTheta (-(q^2)) (-(q^3)) =
        alpha * x * (U * ramanujanTheta (-(q^2)) (-(q^3))) by ring, hUD']
    ring
  have hprodL : (∏ j : Fin 5, (1 - α * (zeta^(j:ℕ) * Complex.exp (t/5)) * U)) = 1 - α^5 * q * U^5 := by
    rw [show (∏ j : Fin 5, (1 - α * (zeta^(j:ℕ) * Complex.exp (t/5)) * U))
        = ∏ j : Fin 5, (1 - zeta^(j:ℕ) * (α * Complex.exp (t/5) * U)) by
      apply Finset.prod_congr rfl
      intro j hj
      ring]
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => 1 - zeta^j * (α * Complex.exp (t/5) * U))]
    rw [primitive_linear_product zeta (α * Complex.exp (t/5) * U) 5 (by norm_num) zeta_primitive]
    congr 1
    rw [show (α * Complex.exp (t/5) * U)^5 = α^5 * q * U^5 by
      rw [mul_pow, mul_pow, hx5]]
  have hprodR : (∏ j : Fin 5, (ch1QuadraticProduct (zeta^(j:ℕ) * Complex.exp (t/5)) beta 1 1 * RNotes.eulerFunction (zeta^(j:ℕ) * Complex.exp (t/5)) / D)) = Qb^5 * E^5 * M^3 / D^5 := by
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_mul_distrib]
    rw [prod_Qb_orbit (Complex.exp (t/5)) hx, prod_E_orbit (Complex.exp (t/5)) hx]
    rw [hx5]
    dsimp only [Qb, E, M]
    ring
  have hB : 1 - α^5 * q * U^5 = Qb^5 * E^5 * M^3 / D^5 := by
    rw [← hprodL, ← hprodR]
    apply Finset.prod_congr rfl
    intro j hj
    have hzeta0 : zeta ≠ 0 := by
      intro h
      have hpow := zeta_primitive.pow_eq_one
      rw [h] at hpow
      norm_num at hpow
    have hz : ‖zeta^(j:ℕ) * Complex.exp (t/5)‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hzeta : ‖zeta‖ = 1 := Complex.norm_eq_one_of_pow_eq_one zeta_primitive.pow_eq_one (by norm_num)
      rw [hzeta, one_pow, one_mul]
      exact hx
    have hz5 : (zeta^(j:ℕ) * Complex.exp (t/5))^5 = q := by
      rw [mul_pow, ← pow_mul, hx5]
      rw [show zeta^((j:ℕ)*5) = 1 by
        exact zeta_pow_eq_one_of_dvd ⟨(j:ℕ), by ring⟩]
      rw [one_mul]
    have hz0 : zeta^(j:ℕ) * Complex.exp (t/5) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hzeta0) hx0
    exact hAgen _ hz hz5 hz0
  -- Step C: the final collapse.
  have hP5ne : P5 ≠ 0 := by
    intro h
    have h0 : P5^2 = 0 := by rw [h]; ring
    rw [hP5] at h0
    exact hE5 h0
  have hS1ne : S1 ≠ 0 := by
    intro h
    have h0 : S1^2 = 0 := by rw [h]; ring
    rw [hS1] at h0
    exact hA1 h0
  have hS2ne : S2 ≠ 0 := by
    intro h
    have h0 : S2^2 = 0 := by rw [h]; ring
    rw [hS2] at h0
    exact hA2 h0
  have hS3ne : S3 ≠ 0 := by
    intro h
    have h0 : S3^2 = 0 := by rw [h]; ring
    rw [hS3] at h0
    exact hA3 h0
  have hS4ne : S4 ≠ 0 := by
    intro h
    have h0 : S4^2 = 0 := by rw [h]; ring
    rw [hS4] at h0
    exact hA4 h0
  have hWne : W ≠ 0 := by
    dsimp only [W]
    exact div_ne_zero (mul_ne_zero hS1ne hS4ne) (mul_ne_zero hS2ne hS3ne)
  have hMne : M ≠ 0 := by
    intro hz
    have h0 : E = 0 := by rw [hE, hz, zero_mul]
    exact hEne h0
  have hQane : Qa ≠ 0 := by
    intro h
    have h0 : Qa * Qb = 0 := by rw [h, zero_mul]
    rw [hQaQb] at h0
    have h1 : (1:ℂ) = 0 := by
      rcases (div_eq_zero_iff.mp h0) with h1 | h1
      · exact h1
      · exact (hMne h1).elim
    exact one_ne_zero h1
  have hQbval : Qb = 1/(M*Qa) := by
    rw [eq_div_iff (mul_ne_zero hMne hQane)]
    rw [mul_comm Qb (M*Qa), mul_assoc, hQaQb]
    field_simp [hMne]
  have hcollapse : 1/W^5 * (1 - α^5 * q * U^5) = P / (P5 * Qa^5) := by
    rw [hB, hQbval, hE, hD, hM, hP_eq]
    dsimp only [W]
    field_simp [hS1ne, hS2ne, hS3ne, hS4ne, hP5ne, hQane, hE5, hMne]
  have hmain : (1 / s)^5 - (α * s)^5 = Complex.exp (-t/2) * P / (P5 * Qa^5) := by
    have hs5 : s^5 = Complex.exp (t/2) * W^5 := by
      rw [hs, mul_pow]
      rw [show (Complex.exp (t/10))^5 = Complex.exp (t/2) by
        rw [← Complex.exp_nat_mul]; congr 1; ring]
    have hL : (1 / s)^5 - (α * s)^5 = Complex.exp (-t/2) * (1/W^5 * (1 - α^5 * q * U^5)) := by
      rw [show (1/s)^5 = 1/s^5 by rw [div_pow, one_pow]]
      rw [show (α*s)^5 = α^5 * s^5 by rw [mul_pow]]
      rw [hs5]
      have hexp : Complex.exp (-t/2) = (Complex.exp (t/2))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      rw [hexp]
      have hq2 : (Complex.exp (t/2))^2 = q := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have hW10 : W^10 = U^5 := by
        rw [show (10:ℕ) = 2*5 by norm_num, pow_mul, hWU]
      field_simp [hWne, Complex.exp_ne_zero (t/2)]
      rw [hq2, hW10]
      ring
    rw [hL, hcollapse]
    ring
  -- match the goal
  have hgoal : (((1 / (ch1SqrtR (t))) ^ 5) - (((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * (ch1SqrtR (t))) ^ 5)) = ((((Complex.exp ((((-t) * 5) / 10))) * (ch1SqrtPoch ((Complex.exp (t))) ((Complex.exp (t))))) / (ch1SqrtPoch (((Complex.exp (t)) ^ 5)) (((Complex.exp (t)) ^ 5)))) / ((ch1QuadraticProduct ((Complex.exp (t))) ((((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) (1) (1)) ^ 5)) := by
    have h := hmain
    dsimp only [s, P, P5, Qa, α, q] at h ⊢
    rw [show (-t) * 5 / 10 = -(t/2) by ring]
    rw [h]
    ring
  exact hgoal
