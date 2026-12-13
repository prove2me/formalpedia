-- Prove2me | solution 2 for Eden.diagonalLinear_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:01.356671+00:00
-- url     : https://prove2.me/submissions/49d61c48-8b5f-4bd9-aed7-52a2eb9ba0f6

import Mathlib
import Definitions.hex_67.hex_18.Def_Eden_DerivativeFrames
import Definitions.hex_46.hex_26.Def_Eden_DerivativeDecomposition
set_option autoImplicit true
noncomputable section
open Eden
theorem solution (d v : PhaseSpace) (i : Fin 5) :
    diagonalLinear d v i = d i * v i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold diagonalLinear; first | rfl | simp_all | ring | omega | grind | aesop)
