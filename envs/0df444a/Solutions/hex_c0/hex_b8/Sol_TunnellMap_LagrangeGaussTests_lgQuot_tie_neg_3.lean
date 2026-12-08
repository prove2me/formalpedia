-- Prove2me | solution 3 for TunnellMap.LagrangeGaussTests.lgQuot_tie_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:10.048494+00:00
-- url     : https://prove2.me/submissions/0cb624ce-f6ee-4b81-ba43-cae8ea83ca4d

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests
theorem solution : lgQuot ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lgQuot; first | rfl | ring | abel | norm_num | simp_all | grind)
