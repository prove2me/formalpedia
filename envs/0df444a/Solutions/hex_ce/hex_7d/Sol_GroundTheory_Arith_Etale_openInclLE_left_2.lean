-- Prove2me | solution 2 for GroundTheory.Arith.Etale.openInclLE_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:44:08.652771+00:00
-- url     : https://prove2.me/submissions/dc8901e6-debd-4efc-a356-3c0e13ce381d

import Mathlib
import Definitions.hex_49.hex_e3.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohPresheaf
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Etale
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
variable {X : Scheme.{u}} (F : X.Modules) (U : X.Etale)
theorem solution {O' O : U.left.Opens} (h : O' ≤ O) :
    (openInclLE U h).left = U.left.homOfLE h := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
