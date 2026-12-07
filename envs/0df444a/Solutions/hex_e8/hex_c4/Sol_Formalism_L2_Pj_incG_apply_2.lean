-- Prove2me | solution 2 for Formalism.L2.Pj.incG_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:45:24.474315+00:00
-- url     : https://prove2.me/submissions/96153c93-0aa7-4d22-b6a7-b6cd824bbb16

import Mathlib
import Definitions.hex_45.hex_bb.Def_Formalism_LocalToGlobal_ProjectiveLattices_ErealAddIInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
variable {K R M W : Type} [Field K] [CommRing R] [Algebra K R] [AddCommMonoid M] (key : W → M)
  (C : W → Submodule K R)
theorem solution (w : W) (F : C w) : incG key C w F = AddMonoidAlgebra.single (key w) (F : R) := by 
  rfl
