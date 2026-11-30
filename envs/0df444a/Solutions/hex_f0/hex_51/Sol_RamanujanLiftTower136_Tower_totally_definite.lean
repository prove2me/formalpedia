-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.totally_definite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:17:03.099027+00:00
-- url     : https://prove2.me/submissions/0f8c8cd9-d807-44af-8ad1-402324a25c82

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.TD136
open RamanujanLiftTower136.Tower QuadraticAlgebra

lemma tauPlus_add (x y : F) : tauPlus (x + y) = tauPlus x + tauPlus y := by
  unfold tauPlus; simp only [re_add, im_add]; push_cast; ring

lemma tauMinus_add (x y : F) : tauMinus (x + y) = tauMinus x + tauMinus y := by
  unfold tauMinus; simp only [re_add, im_add]; push_cast; ring

lemma tauPlus_three : tauPlus 3 = 3 := by
  unfold tauPlus; simp [re_ofNat, im_ofNat]

lemma tauMinus_three : tauMinus 3 = 3 := by
  unfold tauMinus; simp [re_ofNat, im_ofNat]

lemma sqrt17_irr (a b : ℚ) (h : (a : ℝ) + b * Real.sqrt 17 = 0) : a = 0 ∧ b = 0 := by
  have hirr : Irrational (Real.sqrt 17) := Nat.Prime.irrational_sqrt (by norm_num)
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exfalso
    apply hirr
    refine ⟨-a / b, ?_⟩
    push_cast
    field_simp
    linarith

lemma tauPlus_eq_zero (y : F) (h : tauPlus y = 0) : y = 0 := by
  obtain ⟨h1, h2⟩ := sqrt17_irr y.re y.im h
  ext <;> simp [h1, h2]

lemma tauMinus_eq_zero (y : F) (h : tauMinus y = 0) : y = 0 := by
  obtain ⟨h1, h2⟩ := sqrt17_irr y.re (-y.im) (by unfold tauMinus at h; push_cast; linarith)
  ext <;> simp [h1]; linarith

lemma tauPlus_nrd (x : D) : tauPlus (nrd x) = tauPlus x.re ^ 2 + tauPlus x.imI ^ 2 +
    3 * tauPlus x.imJ ^ 2 + 3 * tauPlus x.imK ^ 2 := by
  unfold nrd
  simp only [tauPlus_add, tauPlus_mul, pow_two, tauPlus_three]

lemma tauMinus_nrd (x : D) : tauMinus (nrd x) = tauMinus x.re ^ 2 + tauMinus x.imI ^ 2 +
    3 * tauMinus x.imJ ^ 2 + 3 * tauMinus x.imK ^ 2 := by
  unfold nrd
  simp only [tauMinus_add, tauMinus_mul, pow_two, tauMinus_three]

theorem totally_definite (x : D) (hx : x ≠ 0) : totallyPositive (nrd x) := by
  constructor
  · rw [tauPlus_nrd]
    by_contra hle
    push_neg at hle
    have h0 : tauPlus x.re = 0 ∧ tauPlus x.imI = 0 ∧ tauPlus x.imJ = 0 ∧ tauPlus x.imK = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (tauPlus x.re), sq_nonneg (tauPlus x.imI),
        sq_nonneg (tauPlus x.imJ), sq_nonneg (tauPlus x.imK)]
    apply hx
    ext : 1
    · exact tauPlus_eq_zero _ h0.1
    · exact tauPlus_eq_zero _ h0.2.1
    · exact tauPlus_eq_zero _ h0.2.2.1
    · exact tauPlus_eq_zero _ h0.2.2.2
  · rw [tauMinus_nrd]
    by_contra hle
    push_neg at hle
    have h0 : tauMinus x.re = 0 ∧ tauMinus x.imI = 0 ∧ tauMinus x.imJ = 0 ∧ tauMinus x.imK = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (tauMinus x.re), sq_nonneg (tauMinus x.imI),
        sq_nonneg (tauMinus x.imJ), sq_nonneg (tauMinus x.imK)]
    apply hx
    ext : 1
    · exact tauMinus_eq_zero _ h0.1
    · exact tauMinus_eq_zero _ h0.2.1
    · exact tauMinus_eq_zero _ h0.2.2.1
    · exact tauMinus_eq_zero _ h0.2.2.2

end RamanujanLiftTower136.Tower.TD136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ x : D, tauPlus (nrd x) = tauPlus x.re ^ 2 + tauPlus x.imI ^ 2 +
      3 * tauPlus x.imJ ^ 2 + 3 * tauPlus x.imK ^ 2) ∧
    (∀ x : D, tauMinus (nrd x) = tauMinus x.re ^ 2 + tauMinus x.imI ^ 2 +
      3 * tauMinus x.imJ ^ 2 + 3 * tauMinus x.imK ^ 2) ∧
    (∀ x : D, x ≠ 0 → totallyPositive (nrd x)) :=
  ⟨RamanujanLiftTower136.Tower.TD136.tauPlus_nrd, RamanujanLiftTower136.Tower.TD136.tauMinus_nrd,
    RamanujanLiftTower136.Tower.TD136.totally_definite⟩
