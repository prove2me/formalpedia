-- Prove2me | solution 1 for N4Code.lm_caseB_col2_reduce
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:47.145642+00:00
-- url     : https://prove2.me/submissions/087fa9d9-abf3-4c00-85b4-c9749fe9f439

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_94.hex_55.Thm_N4Code_lm_types_236
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : 0 < count C 2) (h1 : count C 1 = 0) (h4 : count C 4 = 0) (h7 : count C 7 = 0) :
    ∃ Ct : Code n, Equivalent C Ct ∧ 0 < count Ct 1 ∧
      (∀ t : Fin n, colVal (Ct t) = 1 ∨ colVal (Ct t) = 3 ∨ colVal (Ct t) = 5 ∨ colVal (Ct t) = 6) := by
  let Ct : Code n := rowPermutedCode rho23 C
  refine ⟨Ct, rowPermutedCode_equiv rho23 C, ?_, ?_⟩
  · have h2pos : 1 ≤ count C 2 := by omega
    rcases exists_col_of_colVal C 2 h2pos with ⟨t, ht⟩
    have hc : C t = colOfNat 2 := by rw [← colOfNat_colVal (C t), ht]
    have hct : Ct t = col1 := by
      change rowPermute rho23 (C t) = col1
      rw [hc]
      decide
    exact count_pos_of_colVal Ct t (by rw [hct]; decide)
  · intro t
    rcases lm_types_236 C hcols h1 h4 h7 t with hv2 | hv3 | hv5 | hv6
    · have hc : C t = colOfNat 2 := by rw [← colOfNat_colVal (C t), hv2]
      change colVal (rowPermute rho23 (C t)) = 1 ∨ colVal (rowPermute rho23 (C t)) = 3 ∨
        colVal (rowPermute rho23 (C t)) = 5 ∨ colVal (rowPermute rho23 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 3 := by rw [← colOfNat_colVal (C t), hv3]
      change colVal (rowPermute rho23 (C t)) = 1 ∨ colVal (rowPermute rho23 (C t)) = 3 ∨
        colVal (rowPermute rho23 (C t)) = 5 ∨ colVal (rowPermute rho23 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 5 := by rw [← colOfNat_colVal (C t), hv5]
      change colVal (rowPermute rho23 (C t)) = 1 ∨ colVal (rowPermute rho23 (C t)) = 3 ∨
        colVal (rowPermute rho23 (C t)) = 5 ∨ colVal (rowPermute rho23 (C t)) = 6
      rw [hc]
      decide
    · have hc : C t = colOfNat 6 := by rw [← colOfNat_colVal (C t), hv6]
      change colVal (rowPermute rho23 (C t)) = 1 ∨ colVal (rowPermute rho23 (C t)) = 3 ∨
        colVal (rowPermute rho23 (C t)) = 5 ∨ colVal (rowPermute rho23 (C t)) = 6
      rw [hc]
      decide
end N4Code
