-- Prove2me | solution 1 for GlobalTheory.EisCong.const_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:20.373105+00:00
-- url     : https://prove2.me/submissions/fbf70362-efdd-4829-83db-5a97aab8bece

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_EisCong_inv_nat_mem
import Theorems.hex_09.hex_73.Thm_GlobalTheory_EisCong_inv_int_mem
import Theorems.hex_d8.hex_f2.Thm_GlobalTheory_EisCong_binom_second
import Theorems.hex_3a.hex_2f.Thm_GlobalTheory_EisCong_binom_first
import Theorems.hex_0c.hex_20.Thm_GlobalTheory_EisCong_bernoulli_expansion
import Theorems.hex_a9.hex_02.Thm_GlobalTheory_EisCong_frc_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisCong
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EisCong
theorem _root_.solution (hp2 : p ≠ 2) {N : ℕ} (hN : 0 < N) (n m : ℕ) (ζ : K) {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    {α : ℤ} (a₂ : ℤ) (h0 : 0 ≤ α) (h1 : α < (p : ℤ) ^ (n + 1)) :
    ∃ y ∈ pInt p K, (α : K) ^ (m + 1) * smF c 1 (N * p ^ (n + 1)) ζ (N * α) a₂ 0 -
      (p : K) ^ ((n + 1) * (m + 1)) * smF c (m + 2) (N * p ^ (n + 1)) ζ (N * α) a₂ 0 = (p : K) ^ n * y := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : (m : K) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  have hc0 : (c : K) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
    exact_mod_cast this
  set t : ℤ := -(c * α / (p : ℤ) ^ (n + 1)) with ht
  set b : ℤ := c * α + t * (p : ℤ) ^ (n + 1) with hb
  have hb' : (c * α) % (p : ℤ) ^ (n + 1) = b := by
    rw [hb, ht, Int.emod_def]; ring
  have f1 : frc (N * p ^ (n + 1)) (N * α) = (α : ℚ) / (p : ℚ) ^ (n + 1) := by
    rw [frc_mul hN]; push_cast; rw [Int.emod_eq_of_lt h0 h1]
  have f2 : frc (N * p ^ (n + 1)) (c * (N * α)) = (b : ℚ) / (p : ℚ) ^ (n + 1) := by
    rw [mul_left_comm, frc_mul hN]; push_cast; rw [hb']
  have hbK : (b : K) = ((c * α : ℤ) : K) + t * (p : K) ^ (n + 1) := by rw [hb]; push_cast; ring
  have e1 : (α : K) ^ (m + 1) * smF c 1 (N * p ^ (n + 1)) ζ (N * α) a₂ 0 =
      (α : K) ^ (m + 1) * (((c : K) ^ 2 - c) / 2 + c * t) := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
    have d1 : ¬ ((p : ℤ) ^ (n + 1) ∣ α) := fun hd => absurd (Int.le_of_dvd h hd) (not_le.2 h1)
    have d2 : ¬ ((p : ℤ) ^ (n + 1) ∣ c * α) := fun hd => d1 <|
      IsCoprime.dvd_of_dvd_mul_left (IsCoprime.pow_left
        ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hc)) hd
    have d3 : ¬ (((N * p ^ (n + 1) : ℕ) : ℤ) ∣ N * α) := by
      push_cast; rw [mul_dvd_mul_iff_left hN']; exact d1
    have d4 : ¬ (((N * p ^ (n + 1) : ℕ) : ℤ) ∣ c * (N * α)) := by
      push_cast; rw [mul_left_comm, mul_dvd_mul_iff_left hN']; exact d2
    congr 1
    simp only [smF, eisF, const0, if_true, if_neg d3, if_neg d4, f1, f2]
    push_cast
    rw [hbK]
    push_cast
    norm_num
    field_simp
    ring
  obtain ⟨y1, hy1, E1⟩ := bernoulli_expansion (K := K) hp2 n m α
  obtain ⟨y2, hy2, E2⟩ := bernoulli_expansion (K := K) hp2 n m b
  obtain ⟨y3, hy3, E3⟩ := binom_second (K := K) hp2 n m (c * α) t
  obtain ⟨y4, E4⟩ := binom_first (K := K) ((p : ℤ) ^ (n + 1)) (m + 1) (c * α) t
  rw [← hbK] at E3
  rw [Int.cast_pow, Int.cast_natCast, ← hbK] at E4
  have h2 : (2 : K)⁻¹ ∈ pInt p K := by
    simpa using inv_nat_mem (K := K) (p := p) (m := 2)
      fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have hz : (c : K) ^ ((2 : ℤ) - ((m + 2 : ℕ) : ℤ)) = ((c : K)⁻¹) ^ m := by
    rw [show (2 : ℤ) - ((m + 2 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, inv_pow]
  have hci : ((c : K)⁻¹) ^ m ∈ pInt p K := pow_mem (inv_int_mem hc) m
  refine ⟨(c : K) ^ 2 * y1 - ((c : K)⁻¹) ^ m * (y2 + p * y3 - p * y4 * 2⁻¹),
    sub_mem (mul_mem (pow_mem (intCast_mem _ _) _) hy1) (mul_mem hci (sub_mem (add_mem hy2
      (mul_mem (natCast_mem _ _) hy3)) (mul_mem (mul_mem (natCast_mem _ _) (intCast_mem _ _)) h2))), ?_⟩
  rw [e1]
  simp only [smF, eisF, const0, if_true, if_neg (show m + 2 ≠ 1 by omega), f1, f2, hz]
  rw [E3, E4] at E2
  rw [pow_mul]
  have : ∀ u v A B Q : K, Q * (u * (-A) - v * (-B)) = -(u * (Q * A) - v * (Q * B)) := by
    intros; ring
  rw [this, E1, E2]
  push_cast
  rw [inv_pow]
  field_simp
  ring
end GlobalTheory.EisCong
