-- Prove2me | solution 1 for GlobalTheory.PowerSumSmul.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:21:23.036934+00:00
-- url     : https://prove2.me/submissions/aac90d21-9cac-45f3-985c-deca47592e30

import Mathlib
import Definitions.hex_89.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsumSmul
import Theorems.hex_8d.hex_99.Thm_GlobalTheory_PowerSumSmul_psum_eq
import Theorems.hex_b2.hex_bb.Thm_GlobalTheory_PowerSumSmul_term_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.PowerSumSmul
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.PowerSumSmul
theorem _root_.solution (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N) (q f S : ℝ) (hq : 2 < q) (hf : (Fintype.card ι : ℝ) ≤ f)
    (w r : ι → Fin N → ℝ) (hdom : ∀ τ (a b : Fin N), a ≤ b → w τ b ≤ w τ a) (hS : ∀ τ i, |w τ i| ≤ S)
    (hgap : ∀ τ, 4 * f * S ≤ (q - 2) * (w τ ⟨j - 1, by omega⟩ - w τ ⟨j, hjN⟩)) (hD : DegData j q r) :
    0 ≤ ∑ τ, ∑ i, -(w τ i) * r τ i := by
  obtain ⟨P, e, hP, hPe, h1, h2, h3⟩ := hD
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨τ₀⟩⟩
  · simp
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _) (hS τ₀ ⟨0, by omega⟩)
  have hq2 : 0 < q - 2 := by linarith
  have hf0 : 0 ≤ f := le_trans (Nat.cast_nonneg _) hf
  set G0 : ℝ := 4 * f * S / (q - 2) with hG0
  have hG0nn : 0 ≤ G0 := div_nonneg (by positivity) hq2.le
  have hT : ∀ τ, -2 * S * P + G0 * (P - psum r τ j) ≤ ∑ i, -(w τ i) * r τ i := fun τ => by
    have ht := term_ge j hj1 hjN (w τ) (r τ) P (hdom τ)
      (fun m a b => (psum_eq r τ b.le).symm.trans_le (h1 τ m a b)) ((psum_eq r τ le_rfl).symm.trans (h2 τ))
    rw [← psum_eq r τ hjN.le] at ht
    have hN1 : N - 1 < N := by omega
    have e0 : ext (w τ) (N - 1) = w τ ⟨N - 1, hN1⟩ := by simp [ext, hN1]
    have e00 : ext (w τ) 0 = w τ ⟨0, by omega⟩ := by simp [ext, show 0 < N by omega]
    have ej : ext (w τ) (j - 1) = w τ ⟨j - 1, by omega⟩ := by simp [ext, show j - 1 < N by omega]
    have ej' : ext (w τ) j = w τ ⟨j, hjN⟩ := by simp [ext, hjN]
    rw [e0, e00, ej, ej'] at ht
    have a1 := abs_le.1 (hS τ ⟨N - 1, hN1⟩)
    have a2 := abs_le.1 (hS τ ⟨0, by omega⟩)
    have hPs : 0 ≤ P - psum r τ j := by have := h1 τ j hj1 hjN; linarith
    have hg : G0 ≤ w τ ⟨j - 1, by omega⟩ - w τ ⟨j, hjN⟩ := by
      rw [hG0, div_le_iff₀ hq2]; linarith [hgap τ]
    have b1 : -2 * S * P ≤ P * (w τ ⟨N - 1, hN1⟩ - w τ ⟨0, by omega⟩) := by nlinarith
    have b2 : G0 * (P - psum r τ j) ≤ (w τ ⟨j - 1, by omega⟩ - w τ ⟨j, hjN⟩) * (P - psum r τ j) :=
      mul_le_mul_of_nonneg_right hg hPs
    linarith
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (univ : Finset ι)) => hT τ
  have hL : ∑ τ, (-2 * S * P + G0 * (P - psum r τ j)) =
      (Fintype.card ι : ℝ) * (-2 * S * P + G0 * P) + G0 * (e / 2) := by
    rw [← h3]
    simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hL] at hsum
  have hkey : 0 ≤ G0 * (e / 2) - 2 * f * S * P := by
    have : G0 * (e / 2) - 2 * f * S * P = (2 * f * S / (q - 2)) * (e - (q - 2) * P) := by
      rw [hG0]; field_simp; ring
    rw [this]
    exact mul_nonneg (div_nonneg (by positivity) hq2.le) (by linarith)
  have hc : (Fintype.card ι : ℝ) * (S * P) ≤ f * (S * P) := mul_le_mul_of_nonneg_right hf (mul_nonneg hS0 hP)
  have hc2 : 0 ≤ (Fintype.card ι : ℝ) * (G0 * P) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hG0nn hP)
  nlinarith
end GlobalTheory.PowerSumSmul
