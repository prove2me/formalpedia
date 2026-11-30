-- Prove2me | solution 1 for N4Code.colVal_swap12Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:57:46.904987+00:00
-- url     : https://prove2.me/submissions/b9bbd2b0-d3f2-4e91-80fc-30224917d67a

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_7b.hex_d8.Thm_N4Code_rowPermute_swap12_col5
import Theorems.hex_6b.hex_b3.Thm_N4Code_rowPermute_swap12_col3
import Theorems.hex_d7.hex_01.Thm_N4Code_rowPermute_swap12_col6
import Theorems.hex_b7.hex_11.Thm_N4Code_rowPermute_swap12_col1
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (u : Fin n) :
    colVal (swap12Code C u) = swapVal12 (colVal (C u)) := by
  rcases htypes u with h1 | h3 | h5 | h6
  · have hc : C u = col1 := (colVal_eq_one_iff_col1 (C u)).1 h1
    simp [swap12Code, hc, swapVal12, colVal_col1, rowPermute_swap12_col1]
  · have hc : C u = col3 := (colVal_eq_three_iff_col3 (C u)).1 h3
    simp [swap12Code, hc, swapVal12, colVal_col3, colVal_col5, rowPermute_swap12_col3]
  · have hc : C u = col5 := (colVal_eq_five_iff_col5 (C u)).1 h5
    simp [swap12Code, hc, swapVal12, colVal_col3, colVal_col5, rowPermute_swap12_col5]
  · have hc : C u = col6 := (colVal_eq_six_iff_col6 (C u)).1 h6
    simp [swap12Code, hc, swapVal12, colVal_col6, rowPermute_swap12_col6]
end N4Code
