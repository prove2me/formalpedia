-- Prove2me | solution 1 for GlobalTheory.KroneckerCongruence.coeff_pow_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:36.47907+00:00
-- url     : https://prove2.me/submissions/558f4b2b-8ca4-4588-b2c9-606c0ea725cd

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Theorems.hex_df.hex_a2.Thm_GlobalTheory_KroneckerCongruence_pow_coeff_lt
import Theorems.hex_27.hex_6c.Thm_GlobalTheory_KroneckerCongruence_pow_coeff_gt
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence
variable {R : Type} [CommRing R]
namespace GlobalTheory.KroneckerCongruence
theorem _root_.solution (p : ℕ) [hp : Fact p.Prime] [CharP R p] (x : HahnSeries ℚ R) (n : ℚ) :
    (x ^ p).coeff n = (x.coeff (n / p)) ^ p := by
  classical
  haveI : CharP (HahnSeries ℚ R) p :=
    charP_of_injective_ringHom (HahnSeries.C_injective) p
  set N : ℚ := n / p with hN
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpN : (p : ℚ) * N = n := by rw [hN]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  have hkq : ((k : ℚ) + 1) * N = n := by rw [← hpN, hk]; push_cast; ring
  set a := HahnSeries.truncLT N x with ha_def
  set c := HahnSeries.single N (x.coeff N) with hc_def
  set b := x - a - c with hb_def
  have hx : x = a + c + b := by rw [hb_def]; abel
  have ha : ∀ t, a.coeff t ≠ 0 → t < N := by
    intro t ht; by_contra h; push_neg at h; exact ht (HahnSeries.coeff_truncLT_of_le h x)
  have hb : ∀ t, b.coeff t ≠ 0 → N < t := by
    intro t ht; by_contra h; push_neg at h; apply ht
    rw [hb_def, HahnSeries.coeff_sub, HahnSeries.coeff_sub, ha_def, hc_def, HahnSeries.coeff_truncLT]
    rcases h.lt_or_eq with h | h
    · rw [if_pos h, HahnSeries.coeff_single_of_ne h.ne]; simp
    · subst h; simp
  rw [show x ^ p = (a + c + b) ^ p by rw [← hx], add_pow_char, add_pow_char, HahnSeries.coeff_add, HahnSeries.coeff_add]
  have h1 : (a ^ p).coeff n = 0 := by
    by_contra h
    rw [hk] at h
    have := pow_coeff_lt a N ha k n h
    linarith
  have h3 : (b ^ p).coeff n = 0 := by
    by_contra h
    rw [hk] at h
    have := pow_coeff_gt b N hb k n h
    linarith
  have h2 : (c ^ p).coeff n = x.coeff N ^ p := by
    rw [hc_def, HahnSeries.single_pow, nsmul_eq_mul, hpN]; simp
  rw [h1, h2, h3]; simp
end GlobalTheory.KroneckerCongruence
