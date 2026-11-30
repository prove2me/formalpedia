-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_sel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:54:12.231852+00:00
-- url     : https://prove2.me/submissions/75fe1c8d-297b-4322-ad31-41025b5895e3

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution {α : Type} [AddCommMonoid α] (p M : ℕ) (hp : 0 < p) (hM : 0 < M) (A a : ℤ) (f : α) :
    ∑ i ∈ range p, (if A ≡ a + M * i [ZMOD ((p * M : ℕ) : ℤ)] then f else 0) =
      if A ≡ a [ZMOD M] then f else 0 := by
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  by_cases h : A ≡ a [ZMOD M]
  · rw [if_pos h]
    obtain ⟨t, ht⟩ : (M : ℤ) ∣ A - a := Int.ModEq.dvd h.symm
    have hcond : ∀ i : ℕ, i < p →
        (A ≡ a + M * i [ZMOD ((p * M : ℕ) : ℤ)] ↔ (i : ℤ) = t % p) := by
      intro i hi
      rw [Int.modEq_iff_dvd]
      have e : a + M * i - A = M * (i - t) := by linear_combination -ht
      rw [e, show ((p * M : ℕ) : ℤ) = M * p by push_cast; ring, mul_dvd_mul_iff_left hMz]
      constructor
      · intro hd
        have h1 : t % p = (i : ℤ) % p := Int.modEq_iff_dvd.mpr hd
        rw [h1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)]
      · intro he
        rw [he]
        exact (Int.mod_modEq t p).symm.dvd
    obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, (i0 : ℤ) = t % p :=
      ⟨(t % p).toNat, Int.toNat_of_nonneg (Int.emod_nonneg t hp'.ne')⟩
    have hi0lt : i0 < p := by
      have := Int.emod_lt_of_pos t hp'
      rw [← hi0] at this
      exact_mod_cast this
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.mpr hi0lt)]
    · rw [if_pos ((hcond i0 hi0lt).mpr hi0)]
    · intro i hi hne
      rw [if_neg]
      intro hc
      apply hne
      have := (hcond i (Finset.mem_range.mp hi)).mp hc
      exact_mod_cast this.trans hi0.symm
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hc
    apply h
    have hc' : A ≡ a + M * i [ZMOD (p : ℤ) * M] := by
      push_cast at hc
      exact hc
    have h1 : A ≡ a + M * i [ZMOD M] := Int.ModEq.of_mul_left _ hc'
    have h2 : a + M * i ≡ a [ZMOD M] := by
      show (a + M * i) % M = a % M
      exact Int.add_mul_emod_self_left _ _ _
    exact h1.trans h2
end GlobalTheory.EisDist
