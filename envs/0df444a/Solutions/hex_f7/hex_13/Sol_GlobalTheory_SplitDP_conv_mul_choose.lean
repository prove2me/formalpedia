-- Prove2me | solution 1 for GlobalTheory.SplitDP.conv_mul_choose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:26.288072+00:00
-- url     : https://prove2.me/submissions/9799b0bf-664e-4c29-a4a7-fc1c5f21c740

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
namespace GlobalTheory.SplitDP
theorem _root_.solution {R : Type} [CommRing R] (f g : ℕ → R)
    (hf : ∀ a c, f a * f c = ((a + c).choose a : R) * f (a + c))
    (hg : ∀ b d, g b * g d = ((b + d).choose b : R) * g (b + d)) (m n : ℕ) :
    (∑ p ∈ antidiagonal m, f p.1 * g p.2) * (∑ q ∈ antidiagonal n, f q.1 * g q.2) =
      ((m + n).choose m : R) * ∑ r ∈ antidiagonal (m + n), f r.1 * g r.2 := by
  have inner : ∀ p ∈ antidiagonal m,
      ∑ q ∈ antidiagonal n, ((p.1 + q.1).choose p.1 : R) * ((p.2 + q.2).choose p.2 : R) *
          (f (p.1 + q.1) * g (p.2 + q.2)) =
        ∑ r ∈ antidiagonal (m + n), ((r.1.choose p.1 : R) * (r.2.choose p.2 : R)) * (f r.1 * g r.2) := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have hsub : (antidiagonal n).image (fun q : ℕ × ℕ ↦ (p.1 + q.1, p.2 + q.2)) ⊆ antidiagonal (m + n) := by
      intro r hr
      simp only [mem_image, HasAntidiagonal.mem_antidiagonal] at hr ⊢
      obtain ⟨q, hq, rfl⟩ := hr
      simp only
      omega
    rw [← sum_subset hsub, sum_image]
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro r hr hn
      rw [HasAntidiagonal.mem_antidiagonal] at hr
      by_cases h1 : p.1 ≤ r.1
      · by_cases h2 : p.2 ≤ r.2
        · exfalso
          apply hn
          rw [mem_image]
          exact ⟨(r.1 - p.1, r.2 - p.2), by rw [HasAntidiagonal.mem_antidiagonal]; omega,
            Prod.ext (by simp only; omega) (by simp only; omega)⟩
        · rw [Nat.choose_eq_zero_of_lt (by omega : r.2 < p.2)]
          simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : r.1 < p.1)]
        simp
  calc (∑ p ∈ antidiagonal m, f p.1 * g p.2) * (∑ q ∈ antidiagonal n, f q.1 * g q.2)
      = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal n, ((p.1 + q.1).choose p.1 : R) *
          ((p.2 + q.2).choose p.2 : R) * (f (p.1 + q.1) * g (p.2 + q.2)) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        calc f p.1 * g p.2 * (f q.1 * g q.2) = (f p.1 * f q.1) * (g p.2 * g q.2) := by ring
          _ = _ := by rw [hf, hg]; ring
    _ = ∑ p ∈ antidiagonal m, ∑ r ∈ antidiagonal (m + n),
          ((r.1.choose p.1 : R) * (r.2.choose p.2 : R)) * (f r.1 * g r.2) := sum_congr rfl inner
    _ = ∑ r ∈ antidiagonal (m + n),
          (∑ p ∈ antidiagonal m, (r.1.choose p.1 : R) * (r.2.choose p.2 : R)) * (f r.1 * g r.2) := by
        rw [sum_comm]
        simp only [sum_mul]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hr
        rw [← hr, Nat.add_choose_eq]
        push_cast
        rfl
end GlobalTheory.SplitDP
