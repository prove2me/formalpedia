-- Prove2me | solution 1 for N4Code.rowPermute_fix0_cols17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:11.691668+00:00
-- url     : https://prove2.me/submissions/c7ad4830-1a53-41e6-857f-970dbf160169

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_95.hex_07.Thm_N4Code_columns07_of_colVal_le7
import Theorems.hex_a8.hex_78.Thm_N4Code_Columns07_le7
import Theorems.hex_f0.hex_5d.Thm_N4Code_colVal_eq_zero_iff_col0


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (ρ : Equiv (Fin 4) (Fin 4))
    (hρ : ρ (0 : Fin 4) = 0)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7) :
    ∀ t : Fin n, 1 ≤ colVal (rowPermute ρ (C t)) ∧ colVal (rowPermute ρ (C t)) ≤ 7 := by
  intro t
  rcases hcols t with ⟨hge, hle⟩
  have h07 : Columns07 C := columns07_of_colVal_le7 C (fun u => (hcols u).2)
  have h07' : Columns07 (rowPermutedCode ρ C) := by
    intro u
    unfold rowPermutedCode rowPermute
    rw [hρ]
    exact h07 u
  have hle7 : colVal (rowPermute ρ (C t)) ≤ 7 := Columns07_le7 (rowPermutedCode ρ C) h07' t
  have hne0 : C t ≠ col0 := by
    intro heq
    have hcv : colVal (C t) = 0 := by rw [heq]; decide
    omega
  have hge1 : 1 ≤ colVal (rowPermute ρ (C t)) := by
    by_contra hlt
    have hz : colVal (rowPermute ρ (C t)) = 0 := by omega
    have hrow0 : rowPermute ρ (C t) = col0 := (colVal_eq_zero_iff_col0 (rowPermute ρ (C t))).mp hz
    apply hne0
    ext i
    rcases ρ.surjective i with ⟨j, hj⟩
    have hrowj : (rowPermute ρ (C t)) j = false := by
      rw [hrow0]
      rfl
    simpa [rowPermute, col0, hj] using hrowj
  exact ⟨hge1, hle7⟩
end N4Code
