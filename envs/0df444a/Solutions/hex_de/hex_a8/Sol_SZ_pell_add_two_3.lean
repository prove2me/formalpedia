-- Prove2me | solution 3 for SZ.pell_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:31.54311+00:00
-- url     : https://prove2.me/submissions/f37d9e0e-58ee-4bcc-9475-2a6158cc7e2b

import Definitions.hex_2b.hex_66.Def_SZ_PellDesign
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_19.hex_81.Def_SZ_Silver
set_option autoImplicit false
open SZ
open Real
theorem solution (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pell; first | rfl | omega | ring | norm_num | simp_all | grind)
