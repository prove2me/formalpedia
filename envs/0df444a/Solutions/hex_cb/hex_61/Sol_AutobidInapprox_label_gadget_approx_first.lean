-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_first
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:44:18.932912+00:00
-- url     : https://prove2.me/submissions/477f4f79-e9ea-4b5a-a79b-a102721e8ff0

import Mathlib
import Theorems.hex_8e.hex_ce.Thm_AutobidInapprox_label_gadget_approx_min
import Theorems.hex_cb.hex_3a.Thm_AutobidInapprox_label_gadget_approx_spread

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (η M K β : ℝ) (hη : 0 < η)
    (hM : 1 ≤ M) (hK : 0 < K) (hβ0 : 0 ≤ β) (hβ : β < 1) (hL : 2 ≤ Fintype.card L)
    (m : L → ℝ) (x : L → Option L → ℝ)
    (h : (labelGadget L η M K).IsApproxEquilibrium β m x) (hlow : ∀ σ, m σ < (1 - β) * M) :
    ∀ σ, (1 - β) ^ 2 * (Fintype.card L + K) * m σ ≤ M * Fintype.card L + K := by
  intro σ
  have hne : (Finset.univ : Finset L).Nonempty := ⟨σ, Finset.mem_univ σ⟩
  obtain ⟨σ₀, -, hσ₀⟩ := Finset.exists_min_image Finset.univ m hne
  have hmin : ∀ τ, m σ₀ ≤ m τ := fun τ => hσ₀ τ (Finset.mem_univ τ)
  have h1 := label_gadget_approx_min η M K β hη hM hK hβ hL m x h σ₀ hmin
  have h2 := label_gadget_approx_spread η M K β hη hM hK hβ0 hβ m x h hlow σ₀ σ
  have hc : 0 ≤ (1 - β) * (Fintype.card L + K) :=
    mul_nonneg (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_left h2 hc
  nlinarith
