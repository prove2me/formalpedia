-- Prove2me | solution 3 for Formalism.L2.Pj.QAt.TieLDB.locMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:07:45.675386+00:00
-- url     : https://prove2.me/submissions/3614253c-da1d-4ae3-8c27-bcfe0edefa75

import Mathlib
import Definitions.hex_b7.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_TieLDB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.L2.Pj.QAt.TieLDB
open Module
variable {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime]
  {V : Type*} [AddCommGroup V] [Module A V] [Module (Localization.AtPrime p) V]
  [IsScalarTower A (Localization.AtPrime p) V]
variable (H G : Submodule A V)
theorem solution (h : H) :
    locMap p H G (Submodule.Quotient.mk h) = Submodule.Quotient.mk (inc p H h) := by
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
  | (try unfold locMap; try unfold Submodule.Quotient.mk; try unfold inc; first | rfl | ring | abel | norm_num | simp_all | grind)
