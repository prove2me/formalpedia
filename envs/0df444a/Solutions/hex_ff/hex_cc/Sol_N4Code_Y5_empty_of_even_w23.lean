-- Prove2me | solution 1 for N4Code.Y5_empty_of_even_w23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:48.897851+00:00
-- url     : https://prove2.me/submissions/d7922674-38f6-41a1-af6c-4492b97803fc

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_f1.hex_f4.Thm_N4Code_Y5_implies_dP_eq_dRow3_add_one
import Theorems.hex_ca.hex_9f.Thm_N4Code_dRow23_sum_parity

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hcol : C t = col1)
    (heven : Even (hammingDist (row2 C) (row3 C))) :
    ∀ y : Word n, ¬ Y5 C t y := by
  intro y hy
  have hdP : dP C y = dRow C 3 y + 1 := Y5_implies_dP_eq_dRow3_add_one C t y hcol hy
  have hd2 : dRow C 2 y = dRow C 3 y + 1 := by
    unfold dP at hdP
    exact hdP
  have heven' : Even (dRow C 2 y + dRow C 3 y) := (dRow23_sum_parity C y).mpr heven
  have hodd : Odd (dRow C 2 y + dRow C 3 y) := by
    rw [hd2]
    exact ⟨dRow C 3 y, by omega⟩
  rcases heven' with ⟨k, hk⟩
  rcases hodd with ⟨l, hl⟩
  omega
end N4Code
