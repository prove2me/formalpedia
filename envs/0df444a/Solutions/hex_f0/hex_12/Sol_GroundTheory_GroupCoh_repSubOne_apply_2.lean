-- Prove2me | solution 2 for GroundTheory.GroupCoh.repSubOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:52.608983+00:00
-- url     : https://prove2.me/submissions/31124785-6801-498a-a553-cfe2517e9c18

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_48.hex_4f.Def_GroundTheory_TateCohomology_HerbrandRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.GroupCoh
universe w u v
variable {k : Type u} {G : Type v} [CommRing k] [Group G]
theorem solution (A : Rep.{w} k G) (σ : G) (x : A) : repSubOne A σ x = A.ρ σ x - x := by 
  rfl
