-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_of_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:57.625611+00:00
-- url     : https://prove2.me/submissions/1b827bca-2902-46a3-a641-b5d089fc7ac8

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_CharacterGerms_Interface

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

variable {C : Type} [Field C] {V : VF C}

theorem solution {n : ℕ} (h : ¬ V.l ∣ n) {x : C} (hx : V.Ge 0 x)
    (hm : V.MM ((n : C) * x)) : V.MM x := by
  change (0 : WithTop ℝ) ≤ V.v x at hx
  change (0 : WithTop ℝ) < V.v ((n : C) * x) at hm
  change (0 : WithTop ℝ) < V.v x
  have hnat : ∀ k : ℕ, (0 : WithTop ℝ) ≤ V.v (k : C) := by
    intro k
    induction k with
    | zero => simp only [Nat.cast_zero, AddValuation.map_zero, le_top]
    | succ k ih =>
      simpa only [Nat.cast_succ] using
        V.v.map_le_add ih (le_of_eq (V.v.map_one.symm))
  have hint : ∀ z : ℤ, (0 : WithTop ℝ) ≤ V.v (z : C) := by
    intro z
    cases z with
    | ofNat k =>
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hnat k
    | negSucc k =>
      simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
        AddValuation.map_neg] using hnat (k + 1)
  have hmul : ∀ a b : C, (0 : WithTop ℝ) ≤ V.v a →
      (0 : WithTop ℝ) < V.v b → (0 : WithTop ℝ) < V.v (a * b) := by
    intro a b ha hb
    rw [V.v.map_mul]
    exact lt_of_lt_of_le hb (le_add_of_nonneg_left ha)
  have hlx : (0 : WithTop ℝ) < V.v ((V.l : C) * x) := by
    rw [V.v.map_mul, V.v_l]
    exact lt_of_lt_of_le (by norm_num : (0 : WithTop ℝ) < 1)
      (le_add_of_nonneg_right hx)
  have hc : Nat.Coprime V.l n := V.l_prime.coprime_iff_not_dvd.mpr h
  have hz : (1 : ℤ) = (V.l : ℤ) * Nat.gcdA V.l n +
      (n : ℤ) * Nat.gcdB V.l n := by
    simpa only [hc.gcd_eq_one, Int.natCast_one] using Nat.gcd_eq_gcd_ab V.l n
  have hb : (1 : C) = (V.l : C) * (Nat.gcdA V.l n : C) +
      (n : C) * (Nat.gcdB V.l n : C) := by
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : C)) hz
  have heq : x = (Nat.gcdA V.l n : C) * ((V.l : C) * x) +
      (Nat.gcdB V.l n : C) * ((n : C) * x) := by
    calc
      x = (1 : C) * x := (one_mul x).symm
      _ = ((V.l : C) * (Nat.gcdA V.l n : C) +
          (n : C) * (Nat.gcdB V.l n : C)) * x :=
        congrArg (fun z : C => z * x) hb
      _ = _ := by ring
  rw [heq]
  exact V.v.map_lt_add
    (hmul _ _ (hint (Nat.gcdA V.l n)) hlx)
    (hmul _ _ (hint (Nat.gcdB V.l n)) hm)

#print axioms solution
