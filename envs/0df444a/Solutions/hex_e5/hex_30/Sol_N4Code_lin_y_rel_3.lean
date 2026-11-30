-- Prove2me | solution 1 for N4Code.lin_y_rel_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:53.337253+00:00
-- url     : https://prove2.me/submissions/7e2b0a7f-56d4-4589-9b12-d2fe97d72624

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
import Theorems.hex_97.hex_1a.Thm_N4Code_lin_dCode_replace
import Theorems.hex_f0.hex_f2.Thm_N4Code_replace_3_5_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u)
    {y : Word n} (hy : linY3 C t y) :
    dCode C y = linP C y ∧ dCode C y = dCode C' y + 1 := by
  have hrep : C' = replaceColumn C t col5 := replace_3_5_eq C C' t hcol' hsame
  have hdC : dCode C y = min (linO C y) (linP C y) := lin_dCode_eq_min C y
  have hdC' : dCode C' y = min (linO C y) (linPp C t y) := by
    rw [hrep, lin_dCode_replace C t y hcol]
  rcases hy with ⟨h1, h2, h3⟩
  have hdP : dCode C y = linP C y := by
    rw [hdC]
    rw [← h3]
    simp
  have hdC'p : dCode C' y = linPp C t y := by
    have hle : linPp C t y ≤ linO C y := by
      simpa [linPp] using (le_of_lt (lt_of_lt_of_eq h2 h3))
    rw [hdC', min_eq_right hle]
  constructor
  · exact hdP
  · rw [hdP, hdC'p]
    change linP C y = linP C (flipBit t y) + 1
    have h := linP_flip_bounds C t y
    omega
end N4Code
