-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.FreeOrbitCoordinates.freeOrbitEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.850413+00:00
-- url     : https://prove2.me/submissions/8518b7c1-99ee-48a0-b095-3405351107a3

import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_02.hex_47.Def_QEC_Coding_BalancedProduct_FreeOrbitCoordinates
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.FreeOrbitCoordinates
universe u v
variable (G : Type u) (X : Type v) [Group G] [MulAction G X]
theorem solution [IsCancelSMul G X] (x : X) :
    freeOrbitEquiv G X x = (orbitOf G X x, groupCoordinate G X x) := by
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
  | (try unfold freeOrbitEquiv; try unfold orbitOf; try unfold groupCoordinate; first | rfl | simp_all | ring | omega | grind | aesop)
