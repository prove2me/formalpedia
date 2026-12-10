-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:48.946055+00:00
-- url     : https://prove2.me/submissions/1ca9beac-1098-45b4-8776-4b1c3647ca6e

import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_6d.hex_56.Def_RamanujanLostNotebook_PartI_ch10_ch10Nu
import Definitions.hex_b5.hex_85.Def_RamanujanLostNotebook_PartI_ch10_ch10W
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_83.hex_d5.Def_RNotes_P2M_PartI_theorem_10_2_1_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_6`

Title: Corrected finite expansion for nu.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.6).
Follows from: the finite Bailey transformation at `a = 1` (`ch10_bailey_a_upTo`), the
Rogers--Ramanujan pair (`ch10_RR_pair`), and `ch10P_two_mul`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (N : ℕ)
    (hq : ∀ k : ℕ, 0 < k → k ≤ 2 * N → q ^ k ≠ 1) :
    ch10Nu q N =
      (ch10W q 0 N + ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ j * q ^ (j * (5 * j - 1) / 2) *
          (1 + q ^ j) * ch10W q j N) / qPoch (q ^ (N + 1)) q N := by
  have hH : ch10Hyp q (2*N) := ch10Hyp_of_powers q (2*N) hq
  have hPN : ch10P q N ≠ 0 := hH N (by omega)
  have hQ : qPoch (q^(N+1)) q N ≠ 0 := by
    rw [qPoch]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hk' : q^(N+1+k) ≠ 1 := hq (N+1+k) (by omega) (by omega)
    have hterm : q^(N+1) * q^k = q^(N+1+k) := by
      rw [← pow_add, show (N+1)+k = N+1+k by omega]
    rw [hterm]
    exact sub_ne_zero.mpr (Ne.symm hk')
  -- Step 1: rewrite ch10Nu in terms of ch10P.
  have hNu : ch10Nu q N =
      ch10P q N * ∑ j ∈ Finset.range (N+1), q^(j^2) * (1 / ch10P q j) := by
    simp only [ch10Nu, ch10P]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [div_eq_mul_one_div]
  -- Step 2: apply the finite Bailey transformation at a = 1.
  have hpair : ∀ n ≤ N, 1 / ch10P q n =
      ∑ r ∈ Finset.range (n+1),
        (q^(r^2) * ch10au q r) / (ch10P q (n-r) * ch10P q (n+r)) := by
    intro n hn
    have hHn : ch10Hyp q (2*n) := ch10Hyp_mono (by omega) hH
    rw [← ch10_RR_pair q hHn]
  have hBailey := ch10_bailey_a_upTo q N (fun r => q^(r^2) * ch10au q r)
    (fun n => 1 / ch10P q n) hH hpair
  -- Step 3: P N / P (2N) = 1 / qPoch (q^(N+1)) q N.
  have hNu2 : ch10Nu q N = (1 / qPoch (q^(N+1)) q N) *
      ∑ r ∈ Finset.range (N+1),
        q^(r^2) * (q^(r^2) * ch10au q r) * ch10W q r N := by
    rw [hNu, hBailey, ch10P_two_mul]
    field_simp [hPN, hQ]
  -- Step 4: split off r = 0 and reindex to Icc 1 N.
  have hS : (∑ r ∈ Finset.range (N+1),
        q^(r^2) * (q^(r^2) * ch10au q r) * ch10W q r N)
      = ch10W q 0 N + ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ)^j * q^(j*(5*j-1)/2) * (1+q^j) * ch10W q j N := by
    rw [Finset.sum_range_succ']
    have h0 : q^(0^2) * (q^(0^2) * ch10au q 0) * ch10W q 0 N = ch10W q 0 N := by
      simp [ch10au]
    have hIcc : (∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ)^j * q^(j*(5*j-1)/2) * (1+q^j) * ch10W q j N)
        = ∑ k ∈ Finset.range N,
          (-1 : ℂ)^(k+1) * q^((k+1)*(5*(k+1)-1)/2) * (1+q^(k+1)) * ch10W q (k+1) N := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      rw [show N+1-1 = N by omega]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show 1+k = k+1 by omega]
    have hshift : (∑ k ∈ Finset.range N,
        q^((k+1)^2) * (q^((k+1)^2) * ch10au q (k+1)) * ch10W q (k+1) N)
        = ∑ k ∈ Finset.range N,
          (-1 : ℂ)^(k+1) * q^((k+1)*(5*(k+1)-1)/2) * (1+q^(k+1)) * ch10W q (k+1) N := by
      apply Finset.sum_congr rfl
      intro k hk
      have hinner : q^((k+1)^2) * (q^((k+1)^2) * ch10au q (k+1))
          = (-1 : ℂ)^(k+1) * q^((k+1)*(5*(k+1)-1)/2) * (1+q^(k+1)) := by
        have hexp5 : 2*(k+1)^2 + (k+1)*((k+1)-1)/2 = (k+1)*(5*(k+1)-1)/2 := by
          have h := ch10_exp_5j (k+1)
          rw [Nat.choose_two_right] at h
          exact h.symm
        have hqexp : q^(2*(k+1)^2) * q^((k+1)*((k+1)-1)/2)
            = q^((k+1)*(5*(k+1)-1)/2) := by
          rw [← pow_add, hexp5]
        have hk1 : k+1 ≠ 0 := by omega
        simp only [ch10au, hk1, if_false]
        rw [← mul_assoc, ← pow_add, show (k+1)^2+(k+1)^2 = 2*(k+1)^2 by ring]
        rw [← hqexp]
        ring
      rw [hinner]
    rw [hIcc, h0, hshift]
    ring
  rw [hNu2, hS]
  ring

