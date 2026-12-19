-- Prove2me | solution 1 for Prove2MeLassalleStrictLogConcavity.strict_log_concavity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T17:32:17.566305+00:00
-- url     : https://prove2.me/submissions/f76572df-d138-45de-b76c-c5225a1e20d0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_f3.hex_d7.Def_Prove2MeLassalleStrictLogConcavity
import Theorems.hex_8e.hex_49.Thm_Prove2MeLassalleStrictLogConcavity_row_eq_catalan_quotient
import Theorems.hex_85.hex_ce.Thm_Prove2MeLassalleStrictLogConcavity_quotient_strict_log_concavity

-- reduction to the two published child lemmas (retry after children were published)
set_option autoImplicit false

open Prove2MeLassalleStrictLogConcavity

open scoped BigOperators

def lassUf (m : ℕ) : ℤ :=
  if m = 0 then 1 else if m % 2 = 1 then 0 else
    -∑ i : Fin (m / 2),
      (Nat.choose m (2 * (i.val + 1)) : ℤ) * (-1) ^ (i.val + 1) * (catalan (i.val + 1) : ℤ) *
        lassUf (m - 2 * (i.val + 1))
termination_by m
decreasing_by
  have := i.isLt
  omega

lemma lassUf_zero : lassUf 0 = 1 := by
  rw [lassUf]; simp

lemma lassUf_rec (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range (m + 1),
      (Nat.choose (2 * m) (2 * i) : ℤ) * (-1) ^ i * (catalan i : ℤ) * lassUf (2 * m - 2 * i) = 0 := by
  rw [Finset.sum_range_succ']
  have h2 : lassUf (2 * m) = -∑ i ∈ Finset.range m,
      (Nat.choose (2 * m) (2 * (i + 1)) : ℤ) * (-1) ^ (i + 1) * (catalan (i + 1) : ℤ) *
        lassUf (2 * m - 2 * (i + 1)) := by
    rw [lassUf]
    have h0 : 2 * m ≠ 0 := by omega
    have h1 : ¬ (2 * m % 2 = 1) := by omega
    have h3 : 2 * m / 2 = m := by omega
    simp only [h0, h1, if_false]
    rw [Fin.sum_univ_eq_sum_range (fun i => (Nat.choose (2 * m) (2 * (i + 1)) : ℤ) * (-1) ^ (i + 1) * (catalan (i + 1) : ℤ) *
        lassUf (2 * m - 2 * (i + 1))) (2 * m / 2)]
    rw [h3]
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, catalan_zero, Nat.sub_zero]
  linarith

theorem solution (k j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 2*k) :
    row k (j-1) * row k (j+1) < (row k j)^2 := by
  have hA := Prove2MeLassalleStrictLogConcavity.row_eq_catalan_quotient lassUf
    (fun a b => ∑ i ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
      (Nat.choose a (2 * i) : ℤ) * (Nat.choose b (2 * l) : ℤ) * (-1) ^ (i + l) *
        (catalan i : ℤ) * (catalan l : ℤ) * lassUf (a + b - 2 * i - 2 * l))
    lassUf_zero lassUf_rec (fun _ _ => rfl)
  have hB := Prove2MeLassalleStrictLogConcavity.quotient_strict_log_concavity lassUf
    (fun a b => ∑ i ∈ Finset.range (a + 1), ∑ l ∈ Finset.range (b + 1),
      (Nat.choose a (2 * i) : ℤ) * (Nat.choose b (2 * l) : ℤ) * (-1) ^ (i + l) *
        (catalan i : ℤ) * (catalan l : ℤ) * lassUf (a + b - 2 * i - 2 * l))
    lassUf_zero lassUf_rec (fun _ _ => rfl) k j hj hj'
  have e1 := hA k (j - 1) (by omega) (by omega)
  have e2 := hA k j (by omega) (by omega)
  have e3 := hA k (j + 1) (by omega) (by omega)
  have a1 : j - 1 - 1 = j - 2 := by omega
  have a2 : 2 * k + 1 - (j - 1) = 2 * k + 2 - j := by omega
  have a3 : j + 1 - 1 = j := by omega
  have a4 : 2 * k + 1 - (j + 1) = 2 * k - j := by omega
  rw [a1, a2] at e1
  rw [a3, a4] at e3
  have : ((row k (j-1) * row k (j+1) : ℕ) : ℤ) < (((row k j)^2 : ℕ) : ℤ) := by
    push_cast
    rw [e1, e2, e3]
    exact hB
  exact_mod_cast this
