-- Prove2me | solution 1 for SYK.CLT.Rademacher.rademacher_encoding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:59.198535+00:00
-- url     : https://prove2.me/submissions/572c264d-40bb-4b5f-93ac-fb65d2fdff61

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Theorems.hex_bf.hex_36.Thm_SYK_CLT_Rademacher_radE_mono
public import Theorems.hex_d5.hex_48.Thm_SYK_CLT_Rademacher_radE_const_mul
public import Theorems.hex_46.hex_09.Thm_SYK_CLT_Rademacher_subgaussian
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero


section
public section
open Finset Real
open SYK.GaussianChaos
namespace SYK.CLT.Rademacher
private lemma abs_rad (b : Bool) : |rad b| = 1 := by cases b <;> simp [rad]
private lemma rad_pow (b : Bool) (j : ℕ) : rad b ^ j = if Even j then 1 else rad b := by
  have h2 : rad b ^ 2 = 1 := by cases b <;> simp [rad]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos ⟨m, rfl⟩, ← two_mul, pow_mul, h2, one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), pow_succ, pow_mul, h2, one_pow, one_mul]
private lemma abs_sgnSum_le (N : ℕ) (ε : Fin N → Bool) : |sgnSum N ε| ≤ N := by
  unfold sgnSum
  calc |∑ x, rad (ε x)| ≤ ∑ x, |rad (ε x)| := abs_sum_le_sum_abs _ _
    _ = N := by simp [abs_rad]
private lemma newton (N k : ℕ) (ε : Fin N → Bool) :
    (k : ℝ) * chaos N k ε = (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
      (-1) ^ a.1 * chaos N a.1 ε * ∑ x, rad (ε x) ^ a.2 := by
  have h := congrArg (MvPolynomial.eval (fun x => rad (ε x)))
    (MvPolynomial.mul_esymm_eq_sum (Fin N) ℝ k)
  simpa [chaos, MvPolynomial.esymm, MvPolynomial.psum, map_sum, map_prod] using h
private lemma psum_bound (N j : ℕ) (hj : 1 ≤ j) (ε : Fin N → Bool) :
    |∑ x, rad (ε x) ^ j| ≤ (|sgnSum N ε| + √N) ^ j := by
  simp_rw [rad_pow]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN1 : (1 : ℝ) ≤ √N := by
    rw [one_le_sqrt]; exact_mod_cast hN
  have hu : 1 ≤ |sgnSum N ε| + √N := by linarith [abs_nonneg (sgnSum N ε)]
  by_cases he : Even j
  · simp only [he, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.abs_cast]
    have hj2 : 2 ≤ j := by obtain ⟨m, rfl⟩ := he; omega
    calc (N : ℝ) = √N ^ 2 := (sq_sqrt (by positivity)).symm
      _ ≤ (|sgnSum N ε| + √N) ^ 2 := by gcongr; linarith [abs_nonneg (sgnSum N ε)]
      _ ≤ _ := pow_le_pow_right₀ hu hj2
  · simp only [he, if_false]
    calc |∑ x, rad (ε x)| = |sgnSum N ε| := rfl
      _ ≤ (|sgnSum N ε| + √N) ^ 1 := by rw [pow_one]; linarith [sqrt_nonneg (N:ℝ)]
      _ ≤ _ := pow_le_pow_right₀ hu hj
private lemma chaos_bound (N k : ℕ) (ε : Fin N → Bool) :
    |chaos N k ε| ≤ (k + 1).factorial * (|sgnSum N ε| + √N) ^ k := by
  set u := |sgnSum N ε| + √N with hu
  have hu0 : 0 ≤ u := by positivity
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [chaos]
  have hterm : ∀ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
      |(-1) ^ a.1 * chaos N a.1 ε * ∑ x, rad (ε x) ^ a.2| ≤ k.factorial * u ^ k := by
    intro a ha
    simp only [mem_filter, mem_antidiagonal] at ha
    obtain ⟨hs, hlt⟩ := ha
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h1 := ih a.1 hlt
    have h2 := psum_bound N a.2 (by omega) ε
    have hf : ((a.1 + 1).factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc |chaos N a.1 ε| * |∑ x, rad (ε x) ^ a.2|
        ≤ ((a.1 + 1).factorial * u ^ a.1) * u ^ a.2 := by
          gcongr
      _ ≤ (k.factorial * u ^ a.1) * u ^ a.2 := by gcongr
      _ = k.factorial * u ^ k := by rw [mul_assoc, ← pow_add, hs]
  have hsum := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [sum_const] at hsum
  have hcard : ((antidiagonal k).filter (fun a => a.1 < k)).card ≤ k + 1 :=
    (card_filter_le _ _).trans (by simp)
  have hN := congrArg abs (newton N k ε)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast] at hN
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ (k.factorial : ℝ) * u ^ k := by positivity
  have : (k : ℝ) * |chaos N k ε| ≤ (k + 1 : ℝ) * (k.factorial * u ^ k) := by
    rw [hN]
    refine hsum.trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast hcard
  have hfac : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [hfac]
  nlinarith [abs_nonneg (chaos N k ε)]
private lemma pointwise_bound (k N : ℕ) (hN : 1 ≤ N) (c t : ℝ)
    (hc : c * (2 * k + 1).factorial = 1 / 2 ^ (2 * k + 2))
    (ht0 : 0 ≤ t) (ht : t ≤ c / (N : ℝ) ^ (2 * k - 1)) (hk : 1 ≤ k) (ε : Fin N → Bool) :
    |chaos N (2 * k) ε| ^ 3 * exp (t * |chaos N (2 * k) ε|) ≤
      ((2 * k + 1).factorial ^ 3 * 16 ^ (3 * k) * (3 * k).factorial * exp (1 / 4)) *
        (N : ℝ) ^ (3 * k) * exp (sgnSum N ε ^ 2 / (4 * N)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1] at ht
  set B : ℝ := ((2 * (m + 1) + 1).factorial : ℝ) with hB
  set S := chaos N (2 * (m + 1)) ε
  set s := sgnSum N ε
  set u := |s| + √N with hu
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x := s ^ 2 / N with hx
  have hx0 : 0 ≤ x := by positivity
  have hB0 : 0 < B := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hS : |S| ≤ B * u ^ (2 * (m + 1)) := chaos_bound N _ ε
  have hsq : √(N : ℝ) ^ 2 = N := sq_sqrt hN'.le
  have hu2 : u ^ 2 ≤ 2 * N * (1 + x) := by
    have : 2 * N * (1 + x) = 2 * N + 2 * s ^ 2 := by
      rw [hx]; field_simp
    rw [this, hu]
    nlinarith [sq_abs s, sq_nonneg (|s| - √N)]
  have hule : u ≤ 2 * N := by
    have h1 := abs_sgnSum_le N ε
    have h2 : √(N : ℝ) ≤ N := by
      rw [sqrt_le_left hN'.le]; nlinarith
    rw [hu]; linarith
  have hpow : u ^ (2 * (m + 1)) ≤ (1 + x) * 2 ^ (2 * m + 1) * (N : ℝ) ^ (2 * m + 1) := by
    have e : u ^ (2 * (m + 1)) = u ^ 2 * u ^ (2 * m) := by rw [← pow_add]; ring_nf
    rw [e]
    calc u ^ 2 * u ^ (2 * m) ≤ (2 * N * (1 + x)) * (2 * N) ^ (2 * m) := by
          gcongr
      _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring
  have htS : t * |S| ≤ (1 + x) / 8 := by
    have hNp : (0 : ℝ) < (N : ℝ) ^ (2 * m + 1) := by positivity
    calc t * |S| ≤ (c / (N : ℝ) ^ (2 * m + 1)) * (B * u ^ (2 * (m + 1))) := by
          gcongr
          exact ht0.trans ht
      _ = (c * B) * u ^ (2 * (m + 1)) / (N : ℝ) ^ (2 * m + 1) := by ring
      _ ≤ (c * B) * ((1 + x) * 2 ^ (2 * m + 1) * (N : ℝ) ^ (2 * m + 1)) /
            (N : ℝ) ^ (2 * m + 1) := by
          gcongr
          rw [hB, hc]; positivity
      _ = (1 + x) / 8 := by
          rw [hB, hc]; field_simp; ring
  have h3 : |S| ^ 3 ≤ B ^ 3 * (2 * N * (1 + x)) ^ (3 * (m + 1)) := by
    calc |S| ^ 3 ≤ (B * u ^ (2 * (m + 1))) ^ 3 := by gcongr
      _ = B ^ 3 * (u ^ 2) ^ (3 * (m + 1)) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ _ := by gcongr
  have h4 : (1 + x) ^ (3 * (m + 1)) ≤
      8 ^ (3 * (m + 1)) * (3 * (m + 1)).factorial * exp ((1 + x) / 8) := by
    have := pow_div_factorial_le_exp (x := (1 + x) / 8) (by positivity) (3 * (m + 1))
    rw [div_le_iff₀ (by positivity), div_pow] at this
    have h8 : (0 : ℝ) < 8 ^ (3 * (m + 1)) := by positivity
    rw [div_le_iff₀ h8] at this
    linarith
  calc |S| ^ 3 * exp (t * |S|) ≤ (B ^ 3 * (2 * N * (1 + x)) ^ (3 * (m + 1))) *
        exp ((1 + x) / 8) := by gcongr
    _ = B ^ 3 * (2 * N) ^ (3 * (m + 1)) * (1 + x) ^ (3 * (m + 1)) * exp ((1 + x) / 8) := by
        rw [mul_pow]; ring
    _ ≤ B ^ 3 * (2 * N) ^ (3 * (m + 1)) *
        (8 ^ (3 * (m + 1)) * (3 * (m + 1)).factorial * exp ((1 + x) / 8)) *
        exp ((1 + x) / 8) := by gcongr
    _ = (B ^ 3 * 16 ^ (3 * (m + 1)) * (3 * (m + 1)).factorial) * (N : ℝ) ^ (3 * (m + 1)) *
        (exp ((1 + x) / 8) * exp ((1 + x) / 8)) := by
        rw [mul_pow, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
    _ = _ := by
        rw [← exp_add]
        have : (1 + x) / 8 + (1 + x) / 8 = 1 / 4 + s ^ 2 / (4 * N) := by
          rw [hx]; field_simp; ring
        rw [this, exp_add]; ring
end SYK.CLT.Rademacher
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher
namespace SYK.CLT.Rademacher
theorem _root_.solution (q : ℕ) (hq : 4 ≤ q) (hqe : Even q) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, ∀ t : ℝ, 0 ≤ t →
      t ≤ c * (N : ℝ) ^ (-((q : ℝ) - 1)) →
      radE N (fun ε => |chaos N q ε| ^ 3 * exp (t * |chaos N q ε|)) ≤
        C * (N : ℝ) ^ ((3 * q : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 2 * k := by
    obtain ⟨r, hr⟩ := hqe; exact ⟨r, by omega⟩
  have hk : 1 ≤ k := by omega
  set B : ℝ := ((2 * k + 1).factorial : ℝ) with hB
  have hB0 : 0 < B := by positivity
  set A : ℝ := (2 * k + 1).factorial ^ 3 * 16 ^ (3 * k) * (3 * k).factorial * exp (1 / 4)
  set K : ℝ := 2 * exp 1 / (1 - exp (-1 / 2))
  have hA : 0 ≤ A := by positivity
  refine ⟨1 / 2 ^ (2 * k + 2) / B, by positivity, A * K, ?_⟩
  intro N t ht0 ht
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hz : ∀ ε : Fin 0 → Bool, chaos 0 (2 * k) ε = 0 := by
      intro ε
      rw [chaos, powersetCard_eq_empty.mpr (by simp; omega), sum_empty]
    simp only [hz, abs_zero]
    unfold radE
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Nat.cast_zero, zero_rpow (by positivity)]
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ((2 * k : ℕ) : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : (3 * ((2 * k : ℕ) : ℝ)) / 2 = ((3 * k : ℕ) : ℝ) := by push_cast; ring
  rw [e1, rpow_neg hN'.le, rpow_natCast, ← div_eq_mul_inv] at ht
  rw [e2, rpow_natCast]
  have hc : 1 / 2 ^ (2 * k + 2) / B * (2 * k + 1).factorial = 1 / 2 ^ (2 * k + 2) := by
    rw [← hB]; field_simp
  have hpt := fun ε => pointwise_bound k N hN _ t hc ht0 ht hk ε
  refine (radE_mono N hpt).trans ?_
  rw [radE_const_mul]
  have := subgaussian N hN
  have hAN : 0 ≤ A * (N : ℝ) ^ (3 * k) := by positivity
  calc A * (N : ℝ) ^ (3 * k) * radE N (fun ε => exp (sgnSum N ε ^ 2 / (4 * N)))
      ≤ A * (N : ℝ) ^ (3 * k) * K := by gcongr
    _ = A * K * (N : ℝ) ^ (3 * k) := by ring
end SYK.CLT.Rademacher
