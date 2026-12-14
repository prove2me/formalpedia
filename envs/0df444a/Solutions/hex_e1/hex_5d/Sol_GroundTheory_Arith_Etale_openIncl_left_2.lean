-- Prove2me | solution 2 for GroundTheory.Arith.Etale.openIncl_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:38.29849+00:00
-- url     : https://prove2.me/submissions/946f336f-fe06-4d26-90f0-cf9ee19e946a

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
theorem solution (O : U.left.Opens) : (openIncl U O).left = O.ι := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
