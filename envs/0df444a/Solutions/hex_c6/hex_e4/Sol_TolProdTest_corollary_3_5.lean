-- Prove2me | solution 1 for TolProdTest.corollary_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:59:37.262482+00:00
-- url     : https://prove2.me/submissions/79619555-e483-4b6c-a299-408ec48db12c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_ff.hex_43.Def_TolProdTest_zk
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

import Theorems.hex_9b.hex_7d.Thm_TolProdTest_theorem_3_4

set_option autoImplicit false

open Matrix

open TolProdTest
namespace TolProdTest.C35

open scoped ComplexOrder

lemma fq_nonneg {n d q : ℕ} {ρ : Matrix (Config n d) (Config n d) ℂ} (hρ : ρ.PosSemidef)
    (hq : 1 ≤ q) : 0 ≤ fq q ρ := by
  unfold fq
  haveI : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  apply le_ciInf
  intro C
  unfold fC
  apply Real.sSup_nonneg
  rintro r ⟨v, -, rfl⟩
  exact (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg _)).1

/-- `2 log y ≤ y` for `y > 0`. -/
lemma two_log_le {y : ℝ} (hy : 0 < y) : 2 * Real.log y ≤ y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]; ring
  have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  nlinarith [sq_nonneg (Real.sqrt y - 2)]

/-- The binomial bound `dim Sym^k(ℂ^R) ≤ (2ek/R)^R` for `1 ≤ R ≤ k`. -/
lemma binom_bound (k R : ℕ) (hR : 1 ≤ R) (hRk : R ≤ k) :
    (Nat.choose (k + R - 1) k : ℝ) ≤ (2 * Real.exp 1 * k / R) ^ R := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
  have hRr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have e0 : k + (r + 1) - 1 = k + r := by omega
  rw [e0]
  have e1 : Nat.choose (k + r) k = Nat.choose (k + r) r := Nat.choose_symm_of_eq_add rfl
  have e2 : Nat.choose (k + r) r ≤ Nat.choose (k + (r + 1)) (r + 1) := by
    rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.choose_succ_succ']
    exact Nat.le_add_right _ _
  have h3 : (Nat.choose (k + (r + 1)) (r + 1) : ℝ) ≤
      ((k + (r + 1) : ℕ) : ℝ) ^ (r + 1) / (r + 1).factorial :=
    Nat.choose_le_pow_div (r + 1) (k + (r + 1))
  have h4 : ((r + 1 : ℕ) : ℝ) ^ (r + 1) / (r + 1).factorial ≤ Real.exp ((r + 1 : ℕ) : ℝ) :=
    Real.pow_div_factorial_le_exp _ hRr.le (r + 1)
  have hf : (0 : ℝ) < (r + 1).factorial := by exact_mod_cast Nat.factorial_pos (r + 1)
  set M : ℝ := ((k + (r + 1) : ℕ) : ℝ) with hM
  set N : ℝ := ((r + 1 : ℕ) : ℝ) with hN
  have hM0 : 0 ≤ M := by positivity
  have h5 : M ^ (r + 1) / (r + 1).factorial ≤ (Real.exp 1 * M / N) ^ (r + 1) := by
    have hexpN : Real.exp N = Real.exp 1 ^ (r + 1) := by
      rw [← Real.exp_nat_mul, mul_one, hN]
    rw [hexpN] at h4
    rw [div_le_iff₀ hf] at h4
    rw [div_pow, mul_pow, div_le_iff₀ hf]
    have hNp : 0 < N ^ (r + 1) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hNp]
    have hMp : 0 ≤ M ^ (r + 1) := by positivity
    have := mul_le_mul_of_nonneg_left h4 hMp
    nlinarith
  have h6 : Real.exp 1 * M / N ≤ 2 * Real.exp 1 * k / N := by
    apply div_le_div_of_nonneg_right _ hRr.le
    have : M ≤ 2 * k := by
      rw [hM]
      push_cast
      have : ((r + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hRk
      push_cast at this
      linarith
    have := Real.exp_pos 1
    nlinarith
  calc (Nat.choose (k + r) k : ℝ) = (Nat.choose (k + r) r : ℝ) := by rw [e1]
    _ ≤ (Nat.choose (k + (r + 1)) (r + 1) : ℝ) := by exact_mod_cast e2
    _ ≤ M ^ (r + 1) / (r + 1).factorial := h3
    _ ≤ (Real.exp 1 * M / N) ^ (r + 1) := h5
    _ ≤ (2 * Real.exp 1 * k / N) ^ (r + 1) := pow_le_pow_left₀ (by positivity) h6 _

end TolProdTest.C35

open TolProdTest.C35

/-- **Corollary 3.5 (parameters for blockwise spectral projection)**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), p.13: "Let n, d, q be integers with n ≥ 1,
d ≥ 2, q ≥ 1, and let ρ ∈ D((C^d)^{⊗n}). For 0 < ε_sp ≤ 1, set R := ⌈4q/ε_sp⌉,
k_sp := ⌈(8qR max{F_q(ρ), ε_sp}/ε_sp) log(8eq max{F_q(ρ), ε_sp}/ε_sp)⌉. (48) For every integer k ≥ k_sp,
Z_k(ρ)^{1/k} ≤ F_q(ρ) + ε_sp. (49)"

**Formalization Note** `log` is the natural logarithm; ceilings are `Nat.ceil`. -/
theorem solution {n d q : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    (hk : ⌈8 * (q : ℝ) * (⌈4 * (q : ℝ) / ε⌉₊ : ℝ) * max (fq q ρ) ε / ε *
        Real.log (8 * Real.exp 1 * (q : ℝ) * max (fq q ρ) ε / ε)⌉₊ ≤ k) :
    zk ρ k ^ ((1 : ℝ) / k) ≤ fq q ρ + ε := by
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfq0 := fq_nonneg hρ.1 hq
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌈4 * (q : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  rw [← hRdef] at hk
  set m : ℝ := max (fq q ρ) ε with hmdef
  have hm : ε ≤ m := le_max_right _ _
  have hfm : fq q ρ ≤ m := le_max_left _ _
  have hmpos : 0 < m := lt_of_lt_of_le hε hm
  have hRge : 4 * (q : ℝ) / ε ≤ R := by rw [hRdef]; exact Nat.le_ceil _
  have h4q : (4 : ℝ) ≤ 4 * (q : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hR4 : (4 : ℝ) ≤ R := le_trans h4q hRge
  have hRpos : (0 : ℝ) < R := by linarith
  have hqR : (q : ℝ) / R ≤ ε / 4 := by
    rw [div_le_iff₀ hRpos]
    have := mul_le_mul_of_nonneg_left hRge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this
    linarith
  set sv : ℝ := 8 * q * m / ε with hsdef
  have hs8 : 8 ≤ sv := by
    rw [hsdef, le_div_iff₀ hε]
    have : m ≤ q * m := le_mul_of_one_le_left hmpos.le hqr
    have e : 8 * (q : ℝ) * m = 8 * (q * m) := by ring
    rw [e]
    linarith
  have hspos : 0 < sv := by linarith
  have hes : 1 ≤ Real.log (Real.exp 1 * sv) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hspos.ne', Real.log_exp]
    have : 0 ≤ Real.log sv := Real.log_nonneg (by linarith)
    linarith
  set t₀ : ℝ := sv * Real.log (Real.exp 1 * sv) with ht₀def
  have ht₀8 : 8 ≤ t₀ := by
    rw [ht₀def]
    have := mul_le_mul hs8 hes (by norm_num) (by linarith)
    linarith
  have hkR : (R : ℝ) * t₀ ≤ k := by
    have h1 := Nat.le_ceil (8 * (q : ℝ) * (R : ℝ) * m / ε *
      Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε))
    have h2 : ((⌈8 * (q : ℝ) * (R : ℝ) * m / ε *
        Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    have e : 8 * (q : ℝ) * (R : ℝ) * m / ε * Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε) =
        (R : ℝ) * t₀ := by
      rw [ht₀def, hsdef]
      have : 8 * Real.exp 1 * (q : ℝ) * m / ε = Real.exp 1 * (8 * q * m / ε) := by ring
      rw [this]; ring
    linarith
  have hkpos : (0 : ℝ) < k := by
    have := mul_pos hRpos (show (0 : ℝ) < t₀ by linarith)
    linarith
  have hk1 : 1 ≤ k := by
    have : (0 : ℕ) < k := by exact_mod_cast hkpos
    omega
  have hRk : R ≤ k := by
    have : (R : ℝ) ≤ k := by
      have := le_mul_of_one_le_right hRpos.le (show (1 : ℝ) ≤ t₀ by linarith)
      linarith
    exact_mod_cast this
  have hR1n : 1 ≤ R := by exact_mod_cast (show (1 : ℝ) ≤ R by linarith)
  have hBb0 := binom_bound k R hR1n hRk
  have hB10 : (1 : ℝ) ≤ (Nat.choose (k + R - 1) k : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h340 := TolProdTest.theorem_3_4 hn hd ρ hρ q k R hq hk1
    (by exact_mod_cast (show (2:ℝ) ≤ R by linarith))
  generalize (Nat.choose (k + R - 1) k : ℝ) = B at hBb0 hB10 h340
  have hB1 := hB10
  have hBb := hBb0
  -- `log B ≤ R log(2e t)` with `t = k/R`
  set t : ℝ := (k : ℝ) / R with htdef
  have htt₀ : t₀ ≤ t := by rw [htdef, le_div_iff₀ hRpos]; linarith
  have ht1 : 1 ≤ t := by linarith
  have hlogB : Real.log B ≤ R * Real.log (2 * Real.exp 1 * t) := by
    have : Real.log B ≤ Real.log ((2 * Real.exp 1 * k / R) ^ R) :=
      Real.log_le_log (by linarith) hBb
    rw [Real.log_pow] at this
    have e : 2 * Real.exp 1 * (k : ℝ) / R = 2 * Real.exp 1 * t := by rw [htdef]; ring
    rw [e] at this
    exact this
  -- monotonicity of `log(2ex)/x`
  have hL0 : 1 ≤ Real.log (2 * Real.exp 1 * t₀) := by
    have : Real.exp 1 ≤ 2 * Real.exp 1 * t₀ := by
      have he := Real.exp_pos 1
      have := le_mul_of_one_le_right he.le (show (1 : ℝ) ≤ 2 * t₀ by linarith)
      linarith [show 2 * Real.exp 1 * t₀ = Real.exp 1 * (2 * t₀) by ring]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) this
  have hmono : t₀ * Real.log (2 * Real.exp 1 * t) ≤ t * Real.log (2 * Real.exp 1 * t₀) := by
    have ht₀pos : 0 < t₀ := by linarith
    have e : Real.log (2 * Real.exp 1 * t) =
        Real.log (2 * Real.exp 1 * t₀) + Real.log (t / t₀) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hl : Real.log (t / t₀) ≤ t / t₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e]
    have : t₀ * Real.log (t / t₀) ≤ t - t₀ := by
      have := mul_le_mul_of_nonneg_left hl ht₀pos.le
      rw [mul_sub, mul_div_cancel₀ _ ht₀pos.ne', mul_one] at this
      exact this
    have h2 : t - t₀ ≤ (t - t₀) * Real.log (2 * Real.exp 1 * t₀) :=
      le_mul_of_one_le_right (by linarith) hL0
    have e2 : t₀ * (Real.log (2 * Real.exp 1 * t₀) + Real.log (t / t₀)) =
        t₀ * Real.log (2 * Real.exp 1 * t₀) + t₀ * Real.log (t / t₀) := by ring
    have e3 : t * Real.log (2 * Real.exp 1 * t₀) =
        t₀ * Real.log (2 * Real.exp 1 * t₀) + (t - t₀) * Real.log (2 * Real.exp 1 * t₀) := by ring
    rw [e2, e3]
    linarith
  -- `log(2e t₀) ≤ 2 log(e s)`
  have hL2 : Real.log (2 * Real.exp 1 * t₀) ≤ 2 * Real.log (Real.exp 1 * sv) := by
    have hy : 0 < Real.exp 1 * sv := by positivity
    have h2 := two_log_le hy
    have : 2 * Real.exp 1 * t₀ ≤ (Real.exp 1 * sv) ^ 2 := by
      rw [ht₀def]
      calc 2 * Real.exp 1 * (sv * Real.log (Real.exp 1 * sv)) =
          (Real.exp 1 * sv) * (2 * Real.log (Real.exp 1 * sv)) := by ring
        _ ≤ (Real.exp 1 * sv) * (Real.exp 1 * sv) := mul_le_mul_of_nonneg_left h2 hy.le
        _ = (Real.exp 1 * sv) ^ 2 := by ring
    have h2et : 0 < 2 * Real.exp 1 * t₀ :=
      mul_pos (mul_pos two_pos (Real.exp_pos 1)) (show (0 : ℝ) < t₀ by linarith)
    calc Real.log (2 * Real.exp 1 * t₀) ≤ Real.log ((Real.exp 1 * sv) ^ 2) :=
          Real.log_le_log h2et this
      _ = 2 * Real.log (Real.exp 1 * sv) := by rw [Real.log_pow]; push_cast; ring
  -- the exponent bound `(q/k) log B ≤ ε/(4m)`
  have hexp : (q : ℝ) / k * Real.log B ≤ ε / (4 * m) := by
    have hlogBpos : 0 ≤ Real.log B := Real.log_nonneg hB1
    have step1 : (q : ℝ) / k * Real.log B ≤ (q : ℝ) / k * (R * Real.log (2 * Real.exp 1 * t)) :=
      mul_le_mul_of_nonneg_left hlogB (by positivity)
    have e1 : (q : ℝ) / k * (R * Real.log (2 * Real.exp 1 * t)) =
        q * (Real.log (2 * Real.exp 1 * t) / t) := by
      rw [htdef]; field_simp
    have step2 : Real.log (2 * Real.exp 1 * t) / t ≤ Real.log (2 * Real.exp 1 * t₀) / t₀ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have step3 : Real.log (2 * Real.exp 1 * t₀) / t₀ ≤ 2 / sv := by
      rw [div_le_div_iff₀ (by linarith) hspos, ht₀def]
      have := mul_le_mul_of_nonneg_right hL2 hspos.le
      linarith [show 2 * (sv * Real.log (Real.exp 1 * sv)) =
        2 * Real.log (Real.exp 1 * sv) * sv by ring]
    have e2 : (q : ℝ) * (2 / sv) = ε / (4 * m) := by
      rw [hsdef]; field_simp; ring
    calc (q : ℝ) / k * Real.log B ≤ q * (Real.log (2 * Real.exp 1 * t) / t) := by
          rw [← e1]; exact step1
      _ ≤ q * (Real.log (2 * Real.exp 1 * t₀) / t₀) := mul_le_mul_of_nonneg_left step2 (by linarith)
      _ ≤ q * (2 / sv) := mul_le_mul_of_nonneg_left step3 (by linarith)
      _ = ε / (4 * m) := e2
  have hx1 : ε / (4 * m) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hx0 : 0 ≤ (q : ℝ) / k * Real.log B := by
    have := Real.log_nonneg hB1
    positivity
  -- `B^{q/k} ≤ 1 + ε/(2m)`
  have hBq : B ^ ((q : ℝ) / k) ≤ 1 + ε / (2 * m) := by
    rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    have hxle : (q : ℝ) / k * Real.log B ≤ 1 := le_trans hexp hx1
    have habs := Real.abs_exp_sub_one_le (x := (q : ℝ) / k * Real.log B)
      (by rw [abs_of_nonneg hx0]; exact hxle)
    rw [abs_of_nonneg hx0] at habs
    have := (abs_le.mp habs).2
    have e : 2 * (ε / (4 * m)) = ε / (2 * m) := by field_simp; ring
    linarith
  have hB1k : B ^ ((1 : ℝ) / k) ≤ B ^ ((q : ℝ) / k) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (div_le_div_of_nonneg_right hqr (by positivity))
  have hhalf : ε / (2 * m) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h34 := h340
  have hfin : B ^ ((q : ℝ) / k) * fq q ρ + (q : ℝ) / R * B ^ ((1 : ℝ) / k) ≤ fq q ρ + ε := by
    have h1 : B ^ ((q : ℝ) / k) * fq q ρ ≤ (1 + ε / (2 * m)) * fq q ρ :=
      mul_le_mul_of_nonneg_right hBq hfq0
    have h2 : (q : ℝ) / R * B ^ ((1 : ℝ) / k) ≤ ε / 4 * 2 := by
      apply mul_le_mul hqR (by linarith) (by positivity) (by positivity)
    have h3 : ε / (2 * m) * fq q ρ ≤ ε / 2 := by
      calc ε / (2 * m) * fq q ρ ≤ ε / (2 * m) * m := mul_le_mul_of_nonneg_left hfm (by positivity)
        _ = ε / 2 := by field_simp
    have h1' : B ^ ((q : ℝ) / k) * fq q ρ ≤ fq q ρ + ε / (2 * m) * fq q ρ := by
      linarith [h1, show (1 + ε / (2 * m)) * fq q ρ = fq q ρ + ε / (2 * m) * fq q ρ by ring]
    linarith
  exact le_trans h34 hfin
