-- Prove2me | solution 1 for ElliottHalberstam.largeSieve_farey
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.439617+00:00
-- url     : https://prove2.me/submissions/df7a66ab-6a3e-49d4-a367-f7014c70d2db

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_27.hex_6d.Thm_ElliottHalberstam_duality
import Theorems.hex_a4.hex_29.Thm_ElliottHalberstam_dual_largeSieve
import Theorems.hex_bc.hex_7b.Thm_ElliottHalberstam_farey_spaced

section
open Finset

namespace ElliottHalberstam

variable {ι : Type*}

variable [DecidableEq ι]

/-- **The large sieve inequality.** If the `α_r` are `δ`-separated modulo `1`, then
`∑_r |∑_{n < N} a_n e((M + n) α_r)|² ≤ (4N + 5/δ + 4) ∑_{n < N} |a_n|²`. -/
theorem largeSieve (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (M : ℝ) (N : ℕ)
    (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ range N, a n * eC ((M + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 :=
  duality s (range N) (fun r n ↦ eC ((M + n) * α r)) (by positivity)
    (fun b ↦ dual_largeSieve α s hδ hsep b M N) a

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (M : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC ((M + n) * (-(b : ℝ) / q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h := largeSieve fareyPoint (fareyIndex Q) (δ := 1 / (Q : ℝ) ^ 2) (by positivity)
    farey_spaced M N a
  rw [fareyIndex, sum_sigma] at h
  have e : (5 : ℝ) / (1 / (Q : ℝ) ^ 2) = 5 * (Q : ℝ) ^ 2 := by field_simp
  rw [e] at h
  exact h
