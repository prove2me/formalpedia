-- Prove2me | solution 1 for Cycbp.half
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:29:42.988979+00:00
-- url     : https://prove2.me/submissions/bbba6670-b72d-4d3e-b045-5d56a15e721c

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- Every residue `β ≢ ±1` is `2m` with `|m| ≤ h - 1` (`k` odd). -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {β : ℤ} (h0 : -2 * (k : ℤ) ≤ β) (h1 : β < 2 * k)
    (hn : NotPM1 k β) : ∃ m : ℤ, 3 - (k : ℤ) ≤ 2 * m ∧ 2 * m ≤ k - 3 ∧
      (β = 2 * m ∨ β = 2 * m + k ∨ β = 2 * m - k ∨ β = 2 * m + 2 * k ∨ β = 2 * m - 2 * k) := by
  unfold NotPM1 at hn
  rcases (by omega : β < -k ∨ (-k ≤ β ∧ β < 0) ∨ (0 ≤ β ∧ β < k) ∨ k ≤ β) with h | h | h | h
  · rcases Int.emod_two_eq_zero_or_one (β + 2 * k) with e | e
    · exact ⟨(β + 2 * k) / 2, by omega, by omega, by omega⟩
    · exact ⟨(β + k) / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one (β + k) with e | e
    · exact ⟨(β + k) / 2, by omega, by omega, by omega⟩
    · exact ⟨β / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one β with e | e
    · exact ⟨β / 2, by omega, by omega, by omega⟩
    · exact ⟨(β - k) / 2, by omega, by omega, by omega⟩
  · rcases Int.emod_two_eq_zero_or_one (β - k) with e | e
    · exact ⟨(β - k) / 2, by omega, by omega, by omega⟩
    · exact ⟨(β - 2 * k) / 2, by omega, by omega, by omega⟩
