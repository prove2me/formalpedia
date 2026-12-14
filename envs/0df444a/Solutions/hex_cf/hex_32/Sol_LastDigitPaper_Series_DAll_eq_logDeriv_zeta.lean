-- Prove2me | solution 1 for LastDigitPaper.Series.DAll_eq_logDeriv_zeta
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:42:59.1357+00:00
-- url     : https://prove2.me/submissions/25c2f19c-7c2a-4bb0-bd85-02d543fef264

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex ArithmeticFunction

namespace LastDigitPaper.Series.DAllAux

noncomputable def emb (s : ℂ) : Nat.Primes × ℕ → ℂ :=
  fun x => LSeries.term (fun n => (Λ n : ℂ)) s ((x.1 : ℕ) ^ (x.2 + 1))

lemma pow_cpow (p k : ℕ) (s : ℂ) :
    (((p ^ k : ℕ)) : ℂ) ^ s = ((p : ℂ) ^ s) ^ k := by
  rw [← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]
  push_cast; rfl

lemma emb_eq (s : ℂ) (x : Nat.Primes × ℕ) :
    emb s x = (Real.log (x.1 : ℕ) : ℂ) * (((x.1 : ℂ) ^ s)⁻¹) ^ (x.2 + 1) := by
  have hp : 0 < (x.1 : ℕ) := x.1.prop.pos
  unfold emb
  rw [LSeries.term_of_ne_zero (pow_pos hp _).ne', vonMangoldt_apply_pow (Nat.succ_ne_zero _),
    vonMangoldt_apply_prime x.1.prop, pow_cpow, inv_pow, div_eq_mul_inv]

lemma inj (x y : Nat.Primes × ℕ) (h : (x.1 : ℕ) ^ (x.2 + 1) = (y.1 : ℕ) ^ (y.2 + 1)) : x = y := by
  have h1 : x.1 = y.1 := by
    apply Subtype.ext
    have := congrArg Nat.minFac h
    rwa [Nat.Prime.pow_minFac x.1.prop (Nat.succ_ne_zero _),
      Nat.Prime.pow_minFac y.1.prop (Nat.succ_ne_zero _)] at this
  have h2 : x.2 = y.2 := by
    rw [h1] at h
    exact Nat.succ_injective (Nat.pow_right_injective y.1.prop.two_le h)
  exact Prod.ext h1 h2

theorem main {s : ℂ} (hs : 1 < s.re) :
    DAll s = LSeries (fun n => (Λ n : ℂ)) s := by
  have hsum : Summable (LSeries.term (fun n => (Λ n : ℂ)) s) := LSeriesSummable_vonMangoldt hs
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) :=
    fun x y h => inj x y h
  have hsumm : Summable (emb s) := hsum.comp_injective hinj
  have hLS : LSeries (fun n => (Λ n : ℂ)) s = ∑' x, emb s x := by
    unfold LSeries
    symm
    refine Function.Injective.tsum_eq (f := LSeries.term (fun n => (Λ n : ℂ)) s) hinj ?_
    intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; simp [LSeries.term] at hn
    rw [Function.mem_support, LSeries.term_of_ne_zero hn0] at hn
    have hΛ : Λ n ≠ 0 := by
      intro h; apply hn; simp [h]
    have hpp : IsPrimePow n := by
      by_contra h; exact hΛ (vonMangoldt_eq_zero_iff.mpr h)
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    exact ⟨(⟨p, hp⟩, k - 1), by simp only; rw [Nat.sub_add_cancel hk]⟩
  rw [hLS, hsumm.tsum_prod]
  unfold DAll zetaLocal
  refine tsum_congr fun p => ?_
  simp_rw [emb_eq]
  have hq : 1 < ‖(p : ℂ) ^ (s)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
    exact Real.one_lt_rpow (by exact_mod_cast p.prop.one_lt) (by linarith)
  have hq0 : (p : ℂ) ^ s ≠ 0 := by intro h; rw [h] at hq; simp at hq; linarith
  have hr : ‖((p : ℂ) ^ s)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  simp_rw [pow_succ]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_norm_lt_one hr]
  have : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    have : (p : ℂ) ^ s = 1 := sub_eq_zero.mp h
    rw [this] at hq; simp at hq
  field_simp

end LastDigitPaper.Series.DAllAux

theorem solution {s : ℂ} (hs : 1 < s.re) :
    LastDigitPaper.Series.DAll s = - deriv riemannZeta s / riemannZeta s := by
  rw [LastDigitPaper.Series.DAllAux.main hs]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
