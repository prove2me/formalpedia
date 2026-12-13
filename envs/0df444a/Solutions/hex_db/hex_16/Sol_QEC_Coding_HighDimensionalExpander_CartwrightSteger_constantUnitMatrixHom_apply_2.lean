-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrixHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.120872+00:00
-- url     : https://prove2.me/submissions/bffbc888-b15a-4a4a-8867-862212517dd5

import Mathlib
import Definitions.hex_f7.hex_8f.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_BuildingStabilizer
import Definitions.hex_f1.hex_88.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Building_InfinityAction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem solution
    (P : BasePrime) (r : Rank) (u : (ConstantExtension P r)ˣ) :
    constantUnitMatrixHom P r u = constantUnitMatrix P r u := by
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
  | (try unfold constantUnitMatrixHom; try unfold constantUnitMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
