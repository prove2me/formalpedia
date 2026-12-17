-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a392136
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T13:07:39.770724+00:00
-- url     : https://prove2.me/submissions/88ae0d85-5324-4a25-99a1-959833236df6

import Mathlib
import Definitions.hex_7e.hex_38.Def_Sublemma_Rem_oeis_a392136

set_option autoImplicit false

open Problem

-- Problem: OEIS A392136, the self-similarity formulas for the 7-adic exponent of A391956.
-- Upstream: formal-conjectures statements/oeis-a392136.lean:0 (declaration Problem.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! With `v = v₇`, `B n = ∑_{k≤n} v k`, `C n = ∑_{k≤n} k v k`, we have
`a n = ∑_{k≤n} (4k-2n-1) v k = 4 C n - (2n+1) B n`. If `v (N+t) = v t` for `1 ≤ t ≤ d`
(e.g. `7^m ∣ N`, `d < 7^m`), then `B (N+d) = B N + B d` and `C (N+d) = C N + C d + N B d`.
This gives `B (j 7^m) = j B (7^m) + B j`, `B (7^(m+1)) = 7 B (7^m) + 1`,
`a (j 7^m) = j a (7^m)` for `j ≤ 6`, and the first formula by direct substitution. -/

namespace A392136Aux

open Problem

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def v (k : ℕ) : ℤ := (padicValNat 7 k : ℤ)
def Br (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, v (k + 1)
def Cr (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, ((k : ℤ) + 1) * v (k + 1)

theorem val_prod (s : Finset ℕ) (e : ℕ → ℤ) (hs : ∀ k ∈ s, k ≠ 0) :
    padicValRat 7 (∏ k ∈ s, (k : ℚ) ^ e k) = ∑ k ∈ s, e k * v k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hs x (Finset.mem_insert_self x s)
    have hprod : (∏ k ∈ s, (k : ℚ) ^ e k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      exact zpow_ne_zero _ (by exact_mod_cast hs k (Finset.mem_insert_of_mem hk))
    rw [padicValRat.mul (zpow_ne_zero _ hx0) hprod, padicValRat.zpow, padicValRat.of_nat,
      ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))]
    rfl

theorem Icc_range (g : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem a_eq (n : ℕ) : a n = 4 * Cr n - (2 * n + 1) * Br n := by
  unfold a A391956
  rw [val_prod _ _ (fun k hk => by simp only [Finset.mem_Icc] at hk; omega), Icc_range]
  unfold Cr Br
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  push_cast
  ring

theorem v_add (N t m : ℕ) (hN : 7 ^ m ∣ N) (ht0 : 0 < t) (ht : t < 7 ^ m) :
    padicValNat 7 (N + t) = padicValNat 7 t := by
  have hvt : padicValNat 7 t < m := by
    by_contra h
    push Not at h
    have h1 : 7 ^ m ∣ t := (padicValNat_dvd_iff_le (by omega)).2 h
    have := Nat.le_of_dvd ht0 h1
    omega
  have h1 : 7 ^ padicValNat 7 t ∣ N + t :=
    Nat.dvd_add ((Nat.pow_dvd_pow 7 hvt.le).trans hN) pow_padicValNat_dvd
  have h2 : ¬ 7 ^ (padicValNat 7 t + 1) ∣ N + t := by
    intro h
    have h3 : 7 ^ (padicValNat 7 t + 1) ∣ N := (Nat.pow_dvd_pow 7 (by omega)).trans hN
    exact pow_succ_padicValNat_not_dvd (by omega) ((Nat.dvd_add_right h3).1 h)
  apply le_antisymm
  · by_contra h
    push Not at h
    exact h2 ((padicValNat_dvd_iff_le (by omega)).2 h)
  · exact (padicValNat_dvd_iff_le (by omega)).1 h1

theorem v_mul_pow (c m : ℕ) (hc : c ≠ 0) : v (c * 7 ^ m) = v c + m := by
  unfold v
  rw [padicValNat.mul hc (pow_ne_zero _ (by norm_num)), padicValNat.prime_pow]
  simp

theorem v_small (k : ℕ) (h0 : 0 < k) (h7 : k < 7) : v k = 0 := by
  unfold v
  rw [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt h0 h7)]
  rfl

theorem Br_succ (n : ℕ) : Br (n + 1) = Br n + v (n + 1) := by
  unfold Br; rw [Finset.sum_range_succ]

theorem Br_shift (N d : ℕ) (H : ∀ t < d, v (N + t + 1) = v (t + 1)) :
    Br (N + d) = Br N + Br d := by
  unfold Br
  rw [Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl (fun t ht => H t (Finset.mem_range.1 ht))

theorem Cr_shift (N d : ℕ) (H : ∀ t < d, v (N + t + 1) = v (t + 1)) :
    Cr (N + d) = Cr N + Cr d + N * Br d := by
  unfold Cr Br
  rw [Finset.sum_range_add, add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [H t (Finset.mem_range.1 ht)]
  push_cast
  ring

theorem Hpow (j m : ℕ) {d : ℕ} (hd : d < 7 ^ m) :
    ∀ t < d, v (j * 7 ^ m + t + 1) = v (t + 1) := by
  intro t ht
  unfold v
  rw [add_assoc, v_add (j * 7 ^ m) (t + 1) m (dvd_mul_left _ _) (by omega) (by omega)]

theorem Br_small (j : ℕ) (hj : j < 7) : Br j = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have := Finset.mem_range.mp hk
  exact v_small _ (by omega) (by omega)

theorem Br_fac (n : ℕ) : Br n = v (Nat.factorial n) := by
  induction n with
  | zero => simp [Br, v]
  | succ n ih =>
    simp [Br_succ, ih, Nat.factorial_succ, v, padicValNat.mul n.succ_ne_zero (Nat.factorial_ne_zero _), add_comm]

theorem Br_seven (n : ℕ) : Br (7 * n) = Br n + n := by
  simp [Br_fac, v, padicValNat_factorial_mul]

theorem Br_mul (m j : ℕ) : Br (j * 7 ^ m) = j * Br (7 ^ m) + Br j := by
  induction m with
  | zero => simp [Br_fac, v]
  | succ m ih =>
    rw [pow_succ', ← mul_left_comm, Br_seven, Br_seven, ih]
    push_cast
    ring

theorem fr_mul (m j : ℕ) (hj : j < 7) : a (j * 7 ^ m) = j * a (7 ^ m) := by
  induction j with
  | zero => simp [a_eq, Br, Cr]
  | succ i ih =>
    have H : ∀ t < 7 ^ m, v (i * 7 ^ m + t + 1) = v (t + 1) := by
      intro t ht
      by_cases h : t + 1 < 7 ^ m
      · exact Hpow i m h t (by omega)
      · have e : t + 1 = 7 ^ m := by omega
        rw [add_assoc, e, ← Nat.succ_mul, v_mul_pow _ _ (by omega), v_small _ (by omega) hj]
        simp [v]
    have hBi := Br_mul m i
    rw [Br_small i (by omega), add_zero] at hBi
    have ih' := ih (by omega)
    rw [a_eq, a_eq] at ih'
    rw [Nat.succ_mul, a_eq, Br_shift _ _ H, Cr_shift _ _ H, a_eq]
    rw [hBi] at ih' ⊢
    push_cast at ih' ⊢
    linear_combination ih'

end A392136Aux

open A392136Aux Problem

theorem solution :
    (∀ m j k : ℕ, 1 ≤ m → 1 ≤ j → 0 < k → k < 7 →
      a (j * 7 ^ m + 7 ^ (m - 1) * k) =
        a (j * 7 ^ m) + (k : ℤ) * (a (7 ^ (m - 1)) -
          2 * 7 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 j, (A373217 i : ℤ))) ∧
    (∀ m j : ℕ, 1 ≤ j → j < 7 → a (j * 7 ^ m) = (j : ℤ) * a (7 ^ m)) := by
  refine ⟨?_, fun m j _ hj => fr_mul m j hj⟩
  rintro (_ | m) j k hm _ hk hk7
  · omega
  simp only [Nat.add_sub_cancel]
  have H := Hpow j (m+1) (show 7 ^ m * k < 7 ^ (m+1) by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left hk7 (by positivity))
  have hfd := fr_mul m k hk7
  have hBd := Br_mul m k
  rw [mul_comm k, a_eq, a_eq] at hfd
  rw [mul_comm k, Br_small k hk7, add_zero] at hBd
  have hBp : Br (7 ^ (m+1)) = 7 * Br (7 ^ m) + 1 := by
    rw [pow_succ, mul_comm, Br_mul, show (7 : ℕ) = 6 + 1 from rfl, Br_succ, Br_small 6 (by decide)]
    simp [v]
  have hsum : ∑ i ∈ Finset.Icc 1 j, (A373217 i : ℤ) = j + Br j := by
    simp [Icc_range, A373217, Br, v, Finset.sum_add_distrib, add_comm]
  rw [hBd] at hfd
  rw [hsum, a_eq, a_eq, a_eq, Br_shift _ _ H, Cr_shift _ _ H, hBd, Br_mul (m+1) j, hBp]
  push_cast at hfd ⊢
  linear_combination hfd
