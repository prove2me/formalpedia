-- Prove2me | solution 1 for N4Code.totalCounts_rowPermutedCode_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:12:01.288106+00:00
-- url     : https://prove2.me/submissions/f8a845c4-b306-4153-8ae5-8d72b936af7d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7e.hex_67.Thm_N4Code_totalCounts_eq_sum_indicator
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) (S : Finset ℕ)
    (hS : ∀ t : Fin n, colVal (C t) ∈ S)
    (hperm : ∀ v ∈ S, colVal (rowPermute ρ (colOfNat v)) ∈ S) :
    totalCounts (rowPermutedCode ρ C) S = totalCounts C S := by
  rw [totalCounts_eq_sum_indicator, totalCounts_eq_sum_indicator]
  apply Finset.sum_congr rfl
  intro t _
  have hcv : colVal (C t) ∈ S := hS t
  unfold rowPermutedCode
  rw [show rowPermute ρ (C t) = rowPermute ρ (colOfNat (colVal (C t))) by rw [colOfNat_colVal (C t)]]
  have hmem : colVal (rowPermute ρ (colOfNat (colVal (C t)))) ∈ S := hperm (colVal (C t)) hcv
  simp [hcv, hmem]
end N4Code
