-- Prove2me | solution 1 for QuarterSumLadder.apply_neg_one_of_odd_orderOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T01:58:59.750956+00:00
-- url     : https://prove2.me/submissions/457a0234-9982-4fc4-8568-895f228809e3

module
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Definitions.hex_0d.hex_15.Def_QuarterSumLadder_Basic

set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
variable {p : ℕ} [hp : Fact p.Prime]
namespace QuarterSumLadder
theorem _root_.solution {R : Type*} [CommRing R] (χ : MulChar (ZMod p) R)
    (h : Odd (orderOf χ)) : χ (-1) = 1 := by
  obtain ⟨k, hk⟩ := h
  have h1 : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  have h2 : χ (-1) ^ orderOf χ = 1 := by
    rw [← MulChar.pow_apply' χ (by omega), pow_orderOf_eq_one]
    exact MulChar.one_apply isUnit_one.neg
  rw [hk, pow_succ, pow_mul, h1, one_pow, one_mul] at h2
  exact h2
end QuarterSumLadder
