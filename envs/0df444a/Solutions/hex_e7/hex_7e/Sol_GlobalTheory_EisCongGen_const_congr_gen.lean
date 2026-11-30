-- Prove2me | solution 1 for GlobalTheory.EisCongGen.const_congr_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:49.829814+00:00
-- url     : https://prove2.me/submissions/16362f1b-2328-4747-b385-7e0d8c1d2e0c

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeMulBernoulliMem
import Definitions.hex_3b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntModLevelPrimePowEqAddMul
import Theorems.hex_8a.hex_75.Thm_GlobalTheory_EisCongGen_const_j
import Theorems.hex_6f.hex_84.Thm_GlobalTheory_EisCongGen_exists_intMod_levelPrimePow_eq_add_mul
import Theorems.hex_09.hex_62.Thm_GlobalTheory_EisCongGen_not_dvd_of_congr
import Theorems.hex_a8.hex_d3.Thm_GlobalTheory_EisCongGen_not_dvd_lvl
import Theorems.hex_c0.hex_01.Thm_GlobalTheory_EisCongGen_not_dvd_mul
import Theorems.hex_09.hex_73.Thm_GlobalTheory_EisCong_inv_int_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois GlobalTheory.EisCong
open GlobalTheory GlobalTheory.EisCongGen
variable {K : Type} [Field K] [CharZero K]
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.EisCongGen
theorem _root_.solution (hp2 : p ≠ 2) {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N) (n m : ℕ) (ζ : K) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) {α a₁ : ℤ} (a₂ : ℤ) (h0 : 0 ≤ α) (h1 : α < (p : ℤ) ^ (n + 1))
    (ha : a₁ ≡ N * α [ZMOD (p : ℤ) ^ (n + 1)]) :
    ∃ y ∈ pInt p K, (α : K) ^ (m + 1) * smF c 1 (N * p ^ (n + 1)) ζ a₁ a₂ 0 -
      (p : K) ^ ((n + 1) * (m + 1)) * smF c (m + 2) (N * p ^ (n + 1)) ζ a₁ a₂ 0 = (p : K) ^ n * y := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hN0 : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have hm : (m : K) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  have hc0 : (c : K) ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
    exact_mod_cast this
  have hca : c * a₁ ≡ N * (c * α) [ZMOD (p : ℤ) ^ (n + 1)] := by
    have := ha.mul_left c; rwa [mul_left_comm] at this
  obtain ⟨s₁, hs₁⟩ := exists_intMod_levelPrimePow_eq_add_mul n a₁ α ha
  obtain ⟨s₂, hs₂⟩ := exists_intMod_levelPrimePow_eq_add_mul n (c * a₁) (c * α) hca
  obtain ⟨y1, hy1, E1⟩ := const_j (K := K) hp2 hN hpN n m ζ a₁ a₂ α s₁ hs₁
  obtain ⟨y2, hy2, E2⟩ := const_j (K := K) hp2 hN hpN n m ζ (c * a₁) (c * a₂) (c * α) s₂ hs₂
  have hz : (c : K) ^ ((2 : ℤ) - ((m + 2 : ℕ) : ℤ)) = ((c : K) ^ m)⁻¹ := by
    rw [show (2 : ℤ) - ((m + 2 : ℕ) : ℤ) = -(m : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  have hS : (p : K) ^ ((n + 1) * (m + 1)) * smF c (m + 2) (N * p ^ (n + 1)) ζ a₁ a₂ 0 =
      (c : K) ^ 2 * ((p : K) ^ ((n + 1) * (m + 1)) * const0 (m + 2) (N * p ^ (n + 1)) ζ a₁ a₂) -
      ((c : K) ^ m)⁻¹ * ((p : K) ^ ((n + 1) * (m + 1)) * const0 (m + 2) (N * p ^ (n + 1)) ζ (c * a₁) (c * a₂)) := by
    simp only [smF, eisF, ↓reduceIte, hz]; ring
  have hci : ((c : K) ^ m)⁻¹ ∈ pInt p K := by rw [← inv_pow]; exact pow_mem (inv_int_mem hc) m
  refine ⟨-((c : K) ^ 2 * y1 - ((c : K) ^ m)⁻¹ * y2),
    neg_mem (sub_mem (mul_mem (pow_mem (intCast_mem _ _) _) hy1) (mul_mem hci hy2)), ?_⟩
  rw [hS, E1, E2]
  rcases h0.eq_or_lt with h | h
  · rw [← h]; simp; ring
  have d0 := not_dvd_of_congr hpN n h h1 ha
  have d1 := not_dvd_lvl (N := N) n d0
  have d2 := not_dvd_lvl (N := N) n (not_dvd_mul hc d0)
  have f1 : frc (N * p ^ (n + 1)) a₁ = ((N * α + s₁ * (p : ℤ) ^ (n + 1) : ℤ) : ℚ) / ((N : ℚ) * (p : ℚ) ^ (n + 1)) := by
    unfold frc; rw [hs₁]; push_cast; ring
  have f2 : frc (N * p ^ (n + 1)) (c * a₁) = ((N * (c * α) + s₂ * (p : ℤ) ^ (n + 1) : ℤ) : ℚ) /
      ((N : ℚ) * (p : ℚ) ^ (n + 1)) := by
    unfold frc; rw [hs₂]; push_cast; ring
  simp only [smF, eisF, ↓reduceIte, const0, if_neg d1, if_neg d2, f1, f2]
  push_cast
  have hQ : (p : K) ^ n ≠ 0 := pow_ne_zero _ hp0
  simp only [pow_succ (p : K) n]
  generalize (p : K) ^ n = Q at hQ ⊢
  field_simp
  ring
end GlobalTheory.EisCongGen
