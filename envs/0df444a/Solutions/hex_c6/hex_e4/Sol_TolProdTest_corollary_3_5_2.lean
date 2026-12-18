-- Prove2me | solution 2 for TolProdTest.corollary_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:35:53.277523+00:00
-- url     : https://prove2.me/submissions/dcf41d6d-3a1b-48ce-8f29-e0d8621d951a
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

namespace C35Aux

/-- `dim Sym^k(ℂ^R) ≤ (2ek/R)^R` for `R ≤ k`. -/
lemma choose_bound (k R : ℕ) (hR : 1 ≤ R) (hRk : R ≤ k) :
    ((Nat.choose (k + R - 1) k : ℕ) : ℝ) ≤ (2 * Real.exp 1 * k / R) ^ R := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have h1 : Nat.choose (k + R - 1) k ≤ Nat.choose (k + R) R := by
    rw [← Nat.choose_symm_add]
    exact Nat.choose_le_choose k (by omega)
  have h2 : ((Nat.choose (k + R) R : ℕ) : ℝ) ≤ ((k + R : ℕ) : ℝ) ^ R / (R.factorial : ℝ) :=
    Nat.choose_le_pow_div R (k + R)
  have h3 : (R : ℝ) ^ R / (R.factorial : ℝ) ≤ Real.exp R := Real.pow_div_factorial_le_exp (R : ℝ) hR0.le R
  have hf : (0 : ℝ) < R.factorial := by exact_mod_cast Nat.factorial_pos R
  have h4 : ((k + R : ℕ) : ℝ) ^ R / (R.factorial : ℝ) ≤ (Real.exp 1 * (k + R) / R) ^ R := by
    rw [div_le_iff₀ hf, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
    rw [div_le_iff₀ hf] at h3
    have hpos : (0 : ℝ) < (R : ℝ) ^ R := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    push_cast
    have : ((k : ℝ) + R) ^ R * (R : ℝ) ^ R ≤ ((k : ℝ) + R) ^ R * (Real.exp R * R.factorial) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have h5 : (Real.exp 1 * (k + R) / R) ^ R ≤ (2 * Real.exp 1 * k / R) ^ R := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ hR0.le
    have : (R : ℝ) ≤ k := by exact_mod_cast hRk
    nlinarith [Real.exp_pos 1]
  calc ((Nat.choose (k + R - 1) k : ℕ) : ℝ) ≤ ((Nat.choose (k + R) R : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2.trans (h4.trans h5)

/-- `log(2 e x) ≤ 2x/s` whenever `x ≥ s log(e s)` and `s ≥ 1`. -/
lemma log_bound (s x : ℝ) (hs : 1 ≤ s) (hx : s * Real.log (Real.exp 1 * s) ≤ x) :
    Real.log (2 * Real.exp 1 * x) ≤ 2 * x / s := by
  have hs0 : 0 < s := by linarith
  have hles : 1 ≤ Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hs0.ne', Real.log_exp]
    linarith [Real.log_nonneg hs]
  set t := x / s with ht
  have hx' : x = s * t := by rw [ht]; field_simp
  have htl : Real.log (Real.exp 1 * s) ≤ t := by rw [ht, le_div_iff₀ hs0]; linarith
  have ht1 : 1 ≤ t := le_trans hles htl
  have ht0 : 0 < t := by linarith
  have hlogs : Real.log s ≤ t - 1 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hs0.ne', Real.log_exp] at htl; linarith
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  rw [hx', show 2 * Real.exp 1 * (s * t) = 2 * (Real.exp 1 * (s * t)) by ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_mul (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_mul hs0.ne' ht0.ne']
  rw [show 2 * (s * t) / s = 2 * t by field_simp]
  linarith

/-- `exp y ≤ 1 + 2y` on `[0, 1/2]`. -/
lemma exp_le_one_add_two_mul (y : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + 2 * y := by
  rcases hy0.lt_or_eq with hy0 | hy0
  · have h := Real.exp_bound_div_one_sub_of_interval' hy0 (by linarith)
    have : 1 / (1 - y) ≤ 1 + 2 * y := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · subst hy0; simp

end C35Aux

open C35Aux in
theorem solution {n d q : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    (hk : ⌈8 * (q : ℝ) * (⌈4 * (q : ℝ) / ε⌉₊ : ℝ) * max (fq q ρ) ε / ε *
        Real.log (8 * Real.exp 1 * (q : ℝ) * max (fq q ρ) ε / ε)⌉₊ ≤ k) :
    zk ρ k ^ ((1 : ℝ) / k) ≤ fq q ρ + ε := by
  set F := fq q ρ with hFdef
  set m := max F ε with hmdef
  set Rn := ⌈4 * (q : ℝ) / ε⌉₊ with hRndef
  have hm : ε ≤ m := le_max_right _ _
  have hFm : F ≤ m := le_max_left _ _
  have hm0 : 0 < m := lt_of_lt_of_le hε hm
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  -- F ≥ 0
  haveI : Nonempty (Fin n → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hF0 : 0 ≤ F := by
    apply le_ciInf
    intro C
    unfold fC
    apply Real.sSup_nonneg
    rintro x ⟨v, -, rfl⟩
    exact hρ.1.re_dotProduct_nonneg _
  -- R
  have hRr : 4 * (q : ℝ) / ε ≤ (Rn : ℝ) := Nat.le_ceil _
  have h4q : 4 ≤ 4 * (q : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hR4 : (4 : ℝ) ≤ Rn := le_trans h4q hRr
  have hR0 : (0 : ℝ) < Rn := by linarith
  have hR2 : 2 ≤ Rn := by
    have : (2 : ℝ) ≤ Rn := by linarith
    exact_mod_cast this
  -- s
  set s := 8 * (q : ℝ) * m / ε with hsdef
  have hs8 : 8 ≤ s := by
    rw [hsdef, le_div_iff₀ hε]
    nlinarith
  have hles : 1 ≤ Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ s by linarith)]
  have hkreal : s * Rn * Real.log (Real.exp 1 * s) ≤ (k : ℝ) := by
    have h1 := Nat.le_ceil (8 * (q : ℝ) * (Rn : ℝ) * m / ε *
        Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε))
    have h2 : ((⌈8 * (q : ℝ) * (Rn : ℝ) * m / ε *
        Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : 8 * (q : ℝ) * (Rn : ℝ) * m / ε * Real.log (8 * Real.exp 1 * (q : ℝ) * m / ε) =
        s * Rn * Real.log (Real.exp 1 * s) := by
      rw [hsdef]; congr 1
      · ring
      · congr 1; ring
    linarith
  set x := (k : ℝ) / Rn with hxdef
  have hx : s * Real.log (Real.exp 1 * s) ≤ x := by
    rw [hxdef, le_div_iff₀ hR0]; linarith
  have hx8 : 8 ≤ x := by nlinarith
  have hkx : (k : ℝ) = x * Rn := by rw [hxdef]; field_simp
  have hRk : Rn ≤ k := by
    have : (Rn : ℝ) ≤ k := by rw [hkx]; nlinarith
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- the dimension factor
  set D := ((Nat.choose (k + Rn - 1) k : ℕ) : ℝ) with hDdef
  have hD1 : 1 ≤ D := by
    rw [hDdef]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hDb := choose_bound k Rn (by omega) hRk
  have hlogD : Real.log D ≤ Rn * Real.log (2 * Real.exp 1 * x) := by
    have h1 : Real.log D ≤ Real.log ((2 * Real.exp 1 * k / Rn) ^ Rn) :=
      Real.log_le_log (by linarith) hDb
    rw [Real.log_pow] at h1
    have h2 : 2 * Real.exp 1 * (k : ℝ) / Rn = 2 * Real.exp 1 * x := by rw [hxdef]; ring
    rw [h2] at h1; exact h1
  have hlb := log_bound s x (by linarith) hx
  have hexpo : Real.log D * ((q : ℝ) / k) ≤ ε / (4 * m) := by
    have h1 : Real.log D * ((q : ℝ) / k) ≤ Rn * (2 * x / s) * ((q : ℝ) / k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hlogD.trans (mul_le_mul_of_nonneg_left hlb hR0.le)
    have h2 : (Rn : ℝ) * (2 * x / s) * ((q : ℝ) / k) = ε / (4 * m) := by
      rw [hkx, hsdef]; field_simp; ring
    linarith
  have hy : ε / (4 * m) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hDq : D ^ ((q : ℝ) / k) ≤ 1 + ε / (2 * m) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have h1 := Real.exp_le_exp.mpr hexpo
    have h2 := exp_le_one_add_two_mul (ε / (4 * m)) (by positivity) hy
    have h3 : 1 + 2 * (ε / (4 * m)) = 1 + ε / (2 * m) := by field_simp; ring
    linarith
  have hD1k : D ^ ((1 : ℝ) / k) ≤ 2 := by
    have h1 : D ^ ((1 : ℝ) / k) ≤ D ^ ((q : ℝ) / k) := by
      apply Real.rpow_le_rpow_of_exponent_le hD1
      exact div_le_div_of_nonneg_right hq1 hk0.le
    have h2 : ε / (2 * m) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have th := theorem_3_4 hn hd ρ hρ q k Rn hq hk1 hR2
  have t1 : D ^ ((q : ℝ) / k) * F ≤ F + ε / 2 := by
    have h1 : D ^ ((q : ℝ) / k) * F ≤ (1 + ε / (2 * m)) * F := mul_le_mul_of_nonneg_right hDq hF0
    have h2 : ε / (2 * m) * F ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have t2 : (q : ℝ) / Rn * D ^ ((1 : ℝ) / k) ≤ ε / 2 := by
    have h1 : (q : ℝ) / Rn ≤ ε / 4 := by
      rw [div_le_iff₀ hR0]
      rw [div_le_iff₀ hε] at hRr
      linarith
    have h2 : (0 : ℝ) ≤ (q : ℝ) / Rn := by positivity
    have h3 : (0 : ℝ) ≤ D ^ ((1 : ℝ) / k) := Real.rpow_nonneg (by linarith) _
    nlinarith
  linarith
