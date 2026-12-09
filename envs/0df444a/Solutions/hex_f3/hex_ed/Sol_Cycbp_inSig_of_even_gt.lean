-- Prove2me | solution 1 for Cycbp.inSig_of_even_gt
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:32:51.372286+00:00
-- url     : https://prove2.me/submissions/a673aa3f-8bad-4635-8373-70fcd72c1bbf

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

open Cycbp

theorem solution {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hX : Even X)
    (hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * X) : InSig k X := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨Y, rfl⟩ := hX
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m - 2, by omega⟩
  subst hm
  push_cast at hgt
  have hY0 : 0 ≤ Y := by nlinarith
  obtain ⟨y, rfl⟩ : ∃ y : ℕ, Y = y := ⟨Y.toNat, by omega⟩
  have hge : p * (p + 1) ≤ y := by
    have : ((p : ℤ) * (p + 1)) ≤ y := by nlinarith
    exact_mod_cast this
  have hq : p ≤ y / (p + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hge
  have hr : y % (p + 1) < p + 1 := Nat.mod_lt _ (by omega)
  have hqr : y % (p + 1) ≤ y / (p + 1) := by omega
  have hdm : (p + 1) * (y / (p + 1)) + y % (p + 1) = y := Nat.div_add_mod y (p + 1)
  have hdmZ : ((p : ℤ) + 1) * ((y / (p + 1) : ℕ) : ℤ) + ((y % (p + 1) : ℕ) : ℤ) = (y : ℤ) := by
    exact_mod_cast hdm
  refine ⟨y / (p + 1) - y % (p + 1), y % (p + 1), ?_⟩
  rw [Nat.cast_sub hqr]
  generalize y / (p + 1) = q at hdmZ ⊢
  generalize y % (p + 1) = r at hdmZ ⊢
  push_cast
  linear_combination (-2 : ℤ) * hdmZ
