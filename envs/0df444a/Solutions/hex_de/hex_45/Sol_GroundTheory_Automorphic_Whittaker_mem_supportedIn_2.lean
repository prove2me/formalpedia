-- Prove2me | solution 2 for GroundTheory.Automorphic.Whittaker.mem_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:30.514288+00:00
-- url     : https://prove2.me/submissions/7584e5b9-8cb7-40f6-9405-d25eb6b40659

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_c9.Def_GroundTheory_AutomorphicForms_WhittakerLSpace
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
open Set Topology
variable {X : Type*} [TopologicalSpace X]
theorem solution {U : Set X} {f : X → ℂ} :
    f ∈ supportedIn U ↔ f ∈ locallyConstantCompactSupport X ℂ ℂ ∧ Function.support f ⊆ U := by 
  exact Iff.rfl
