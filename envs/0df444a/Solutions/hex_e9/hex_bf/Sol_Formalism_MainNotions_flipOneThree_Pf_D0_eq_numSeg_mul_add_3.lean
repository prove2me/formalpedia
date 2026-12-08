-- Prove2me | solution 3 for Formalism.MainNotions.flipOneThree.Pf.D0_eq_numSeg_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:36:11.332389+00:00
-- url     : https://prove2.me/submissions/9065800f-aa14-4a54-b539-24bedadbae16

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
theorem solution (K : Cst) (X : Dat) :
    X.D0 K = (numSeg X.TT : ℝ) * (K.CA * X.Y ^ 2 * (X.N₁ : ℝ) ^ 2 * X.k ^ 2 * lgA X.p X.a X.m +
      2 * (2 * X.N * X.k * Real.logb X.p X.a)) + 4 * (2 * X.N * X.k * Real.logb X.p X.a) := by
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
  | (try unfold X.k; try unfold lgA; try unfold X.p; first | rfl | ring | abel | norm_num | simp_all | grind)
