-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.adele_add_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:08.114221+00:00
-- url     : https://prove2.me/submissions/8760ff77-b775-4698-9c4c-d1188f241949

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (p q : 𝔸[K]) : (p + q).1 = p.1 + q.1 := by 
  rfl
