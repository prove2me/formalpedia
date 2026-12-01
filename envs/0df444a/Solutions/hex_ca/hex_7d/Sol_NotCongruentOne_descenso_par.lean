-- Prove2me | solution 1 for NotCongruentOne.descenso_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:28.925957+00:00
-- url     : https://prove2.me/submissions/c8ef346d-c80c-4c1e-8729-6c35fbc908c8

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {o e x y : ℤ} (ho : 0 < o) (he : 0 < e) (hx : 0 < x) (ho2 : o % 2 = 1)
    (he2 : e % 2 = 0) (hoe : Int.gcd o e = 1) (hxoe : x ^ 2 = o ^ 2 + e ^ 2)
    (hy : y ^ 2 = 2 * o * e) :
    ∃ u v q, Sol u v q ∧ u.natAbs < x.natAbs := by
  obtain ⟨e', rfl⟩ : 2 ∣ e := Int.dvd_of_emod_eq_zero he2
  have he' : 0 < e' := by linarith
  have hy2 : (2 : ℤ) ∣ y := by
    have h2 : ((2 : ℕ) : ℤ) ∣ y := Int.Prime.dvd_pow' (k := 2) Nat.prime_two
      (by rw [hy]; exact ⟨o * (2 * e'), by push_cast; ring⟩)
    exact_mod_cast h2
  obtain ⟨y', rfl⟩ := hy2
  have hy' : o * e' = y' ^ 2 :=
    mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination -hy)
  have hoe' : Int.gcd o e' = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hoe).of_mul_right_right
  -- o and e' are squares
  obtain ⟨q, hq⟩ := Int.sq_of_gcd_eq_one hoe' hy'
  have hq' : o = q ^ 2 := hq.resolve_right (by intro h; nlinarith [sq_nonneg q])
  -- (o, 2e', x) is a primitive Pythagorean triple with o odd
  have ht : PythagoreanTriple o (2 * e') x := by
    delta PythagoreanTriple
    linear_combination -hxoe
  obtain ⟨r, s, h1, h2, h3, h4, -, h6⟩ := ht.coprime_classification' hoe ho2 hx
  have hrs : e' = r * s := mul_left_cancel₀ (two_ne_zero) (by linear_combination h2)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hrs; linarith
  have hr : 0 < r := lt_of_le_of_ne h6 (Ne.symm hr0)
  have hs : 0 < s := by
    rcases le_or_gt s 0 with hs | hs
    · have : r * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le hs
      linarith
    · exact hs
  -- r and s are squares, since r * s = e' is
  obtain ⟨p, hp⟩ : ∃ p, e' = p ^ 2 := by
    obtain ⟨p, hp⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact hoe')
      (by rw [mul_comm]; exact hy')
    exact ⟨p, hp.resolve_right (by intro h; nlinarith [sq_nonneg p])⟩
  have hrsp : r * s = p ^ 2 := by rw [← hrs, hp]
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one h4 hrsp
  have hu' : r = u ^ 2 := hu.resolve_right (by intro h; nlinarith [sq_nonneg u])
  have h4' : Int.gcd s r = 1 := by rw [Int.gcd_comm]; exact h4
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one h4' (by rw [mul_comm]; exact hrsp)
  have hv' : s = v ^ 2 := hv.resolve_right (by intro h; nlinarith [sq_nonneg v])
  refine ⟨u, v, q, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro rfl; simp at hv'; linarith
  · rintro rfl; simp at hq'; linarith
  · rw [← hq', h1, hu', hv']; ring
  · rw [Int.natAbs_lt_iff_sq_lt]
    have hr1 : 1 ≤ r := by omega
    have hx1 : 1 ≤ x := by omega
    have hs2 : 0 < s ^ 2 := by positivity
    have hrr : r ≤ r ^ 2 := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_left hr1 hr.le
    have hxx : x ≤ x ^ 2 := by
      rw [sq]; simpa using mul_le_mul_of_nonneg_left hx1 hx.le
    calc u ^ 2 = r := hu'.symm
      _ ≤ r ^ 2 := hrr
      _ < r ^ 2 + s ^ 2 := by linarith
      _ = x := h3.symm
      _ ≤ x ^ 2 := hxx
end NotCongruentOne
