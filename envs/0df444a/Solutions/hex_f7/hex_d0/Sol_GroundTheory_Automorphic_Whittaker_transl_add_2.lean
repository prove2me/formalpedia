-- Prove2me | solution 2 for GroundTheory.Automorphic.Whittaker.transl_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:21:51.073809+00:00
-- url     : https://prove2.me/submissions/3c5733fd-eb33-4a6d-b2f6-06b9db5c0e7d

import Mathlib
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Set Topology MulAction
open scoped Pointwise
variable {X : Type*} {H : Type*} [Group H] [MulAction H X]
theorem solution (h : H) (f g : X → ℂ) : transl h (f + g) = transl h f + transl h g := by 
  ext x
  rfl
