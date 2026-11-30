-- Prove2me | solution 1 for GlobalTheory.PDA.IsExpSer.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:17.830713+00:00
-- url     : https://prove2.me/submissions/660ab507-3973-4191-b25d-7e45b539d690

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace IsExpSer
theorem _root_.solution {R : Type} [CommRing R] {f g : PowerSeries R} (hf : IsExpSer f) (hg : IsExpSer g) :
    IsExpSer (f * g) := by
  refine ⟨by simp [PowerSeries.coeff_mul, hf.1, hg.1], fun m n ↦ ?_⟩
  simp only [PowerSeries.coeff_mul, Finset.sum_mul_sum]
  have key : ∀ x ∈ antidiagonal m, ∑ y ∈ antidiagonal n, coeff x.1 f * coeff x.2 g * (coeff y.1 f * coeff y.2 g) =
      ∑ z ∈ antidiagonal (m + n), ((z.1.choose x.1 * z.2.choose x.2 : ℕ) : R) * (coeff z.1 f * coeff z.2 g) := by
    rintro ⟨i, j⟩ hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp only at hx
    have e1 : ∀ y ∈ antidiagonal n, coeff i f * coeff j g * (coeff y.1 f * coeff y.2 g) =
        (fun z : ℕ × ℕ ↦ ((z.1.choose i * z.2.choose j : ℕ) : R) * (coeff z.1 f * coeff z.2 g))
          (i + y.1, j + y.2) := by
      intro y _
      simp only
      rw [show coeff i f * coeff j g * (coeff y.1 f * coeff y.2 g) =
        (coeff i f * coeff y.1 f) * (coeff j g * coeff y.2 g) by ring, hf.2, hg.2]
      push_cast; ring
    let F : ℕ × ℕ → R := fun z ↦ ((z.1.choose i * z.2.choose j : ℕ) : R) * (coeff z.1 f * coeff z.2 g)
    let G : ℕ × ℕ → ℕ × ℕ := fun y ↦ (i + y.1, j + y.2)
    have inj : ∀ a ∈ antidiagonal n, ∀ b ∈ antidiagonal n, G a = G b → a = b := by
      intro a _ b _ h; simp only [G, Prod.mk.injEq] at h; ext <;> omega
    refine ((Finset.sum_congr rfl e1).trans (Finset.sum_image (f := F) inj).symm).trans ?_
    refine Finset.sum_subset ?_ ?_
    · intro z hz
      simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := hz
      show i + y.1 + (j + y.2) = m + n
      omega
    · rintro ⟨a, b⟩ hz hn
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, not_exists, not_and, G, Prod.mk.injEq] at hn
      by_cases ha : i ≤ a
      · by_cases hb : j ≤ b
        · exfalso; refine hn (a - i, b - j) ?_ ?_ ?_ <;> dsimp only <;> omega
        · simp only [F]; rw [Nat.choose_eq_zero_of_lt (by omega : b < j)]; simp
      · simp only [F]; rw [Nat.choose_eq_zero_of_lt (by omega : a < i)]; simp
  rw [Finset.sum_congr rfl key, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.add_choose_eq, hz]
end IsExpSer
end GlobalTheory.PDA
