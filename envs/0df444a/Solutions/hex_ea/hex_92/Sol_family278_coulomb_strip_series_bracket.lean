-- Prove2me | solution 1 for family278_coulomb_strip_series_bracket
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-11T14:39:30.178191+00:00
-- url     : https://prove2.me/submissions/2c6e9e36-0752-4734-893d-949826362475

import Mathlib

set_option autoImplicit false

namespace Family278

open scoped BigOperators

/-- The explicit majorant term for the strip derivative estimates. -/
noncomputable def term (n : ℕ) : ℝ := 20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n / ((2 * n).factorial : ℝ)

theorem term_nonneg (n : ℕ) : 0 ≤ term n := by
  unfold term
  positivity

theorem tail_step (n : ℕ) (hn : 20 ≤ n) : term (n + 1) ≤ term n / 4 := by
  have hn20 : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : (0 : ℝ) ≤ n + 2 := by positivity
  have hv : (0 : ℝ) ≤ 2 * (n + 1) := by positivity
  have hs : ((n : ℝ) + 2) ^ 2 ≤ (2 * ((n : ℝ) + 1)) ^ 2 :=
    (sq_le_sq₀ hu hv).2 (by linarith)
  have hd : (1600 : ℝ) ≤ (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) := by
    calc
      (1600 : ℝ) = 40 * 40 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg ((n : ℝ) + 1))
  have hpoly : (400 : ℝ) * ((n : ℝ) + 2) ^ 2 ≤
      ((n : ℝ) + 1) ^ 2 * ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)) := by
    nlinarith only [hs, hm]
  let F : ℝ := ((2 * n).factorial : ℝ)
  let D : ℝ := (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2)
  have hF : 0 < F := by
    dsimp [F]
    exact_mod_cast Nat.factorial_pos (2 * n)
  have hD : 0 < D := by dsimp [D]; positivity
  have hfac : ((2 * (n + 1)).factorial : ℝ) = F * D := by
    have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [he, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    dsimp [F, D]
    ring
  have hright : term n / 4 = (20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n) / (4 * F) := by
    unfold term
    change (20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n / F) / 4 = _
    field_simp
  rw [hright, term, hfac, pow_succ (100 : ℝ) n]
  push_cast
  apply (div_le_div_iff₀ (mul_pos hF hD) (by positivity : 0 < 4 * F)).2
  have hmul := mul_le_mul_of_nonneg_right hpoly ((show (0 : ℝ) ≤ 20 * 100 ^ n * F by positivity))
  dsimp [D]
  nlinarith only [hmul]

theorem tail_bound (k : ℕ) : term (k + 20) ≤ term 20 * (1 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := tail_step (k + 20) (by omega)
    rw [show k + 1 + 20 = k + 20 + 1 by omega, pow_succ]
    calc
      term (k + 20 + 1) ≤ term (k + 20) / 4 := hs
      _ ≤ (term 20 * (1 / 4 : ℝ) ^ k) / 4 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = _ := by ring

theorem sum_bracket : Summable term ∧ 8480189 < ∑' n, term n ∧ ∑' n, term n < 8480190 := by
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hcompare := hgeom.mul_left (term 20)
  have htail : Summable (fun n : ℕ => term (n + 20)) :=
    hcompare.of_nonneg_of_le (fun _ => term_nonneg _) tail_bound
  have ht : Summable term := (summable_nat_add_iff 20).1 htail
  have hle : (∑' n : ℕ, term (n + 20)) ≤ (4 / 3 : ℝ) * term 20 := by
    calc
      _ ≤ ∑' n : ℕ, term 20 * (1 / 4 : ℝ) ^ n := htail.tsum_le_tsum tail_bound hcompare
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hnonneg : 0 ≤ ∑' n : ℕ, term (n + 20) := tsum_nonneg (fun _ => term_nonneg _)
  have hlo : (8480189 : ℝ) < ∑ n ∈ Finset.range 20, term n := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
  have hhi : (∑ n ∈ Finset.range 20, term n) + (4 / 3 : ℝ) * term 20 < 8480190 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
  refine ⟨ht, ?_, ?_⟩ <;> rw [← ht.sum_add_tsum_nat_add 20] <;> linarith

theorem coefficient_bound (s : ℝ) (hs : 0 ≤ s) (hhi : s ≤ 8480190) :
    2 * (s + 1) + 2 * (3 * s + 3) + 6 * (s + 1) ^ 2 < 432000000000000 := by
  have hsq : (s + 1) ^ 2 ≤ (8480191 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by linarith) (by norm_num)).2 (by linarith)
  nlinarith only [hhi, hsq]

end Family278


open scoped BigOperators

theorem solution :
    let a : ℕ → ℝ := fun n => 20 * (1 + (n : ℝ)) ^ 2 * 100 ^ n / ((2 * n).factorial : ℝ)
    let s := ∑' n, a n
    Summable a ∧ 8480189 < s ∧ s < 8480190 ∧
      2 * (s + 1) + 2 * (3 * s + 3) + 6 * (s + 1) ^ 2 < 432000000000000 := by
  obtain ⟨hs, hlo, hhi⟩ := Family278.sum_bracket
  have hn : 0 ≤ ∑' n, Family278.term n := by linarith only [hlo]
  exact ⟨hs, hlo, hhi, Family278.coefficient_bound _ hn hhi.le⟩
