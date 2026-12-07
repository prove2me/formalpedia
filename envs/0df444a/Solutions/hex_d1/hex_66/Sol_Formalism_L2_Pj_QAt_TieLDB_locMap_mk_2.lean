-- Prove2me | solution 2 for Formalism.L2.Pj.QAt.TieLDB.locMap_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:25.136032+00:00
-- url     : https://prove2.me/submissions/99521767-cade-4c47-b39f-10e3c5389ecc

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
