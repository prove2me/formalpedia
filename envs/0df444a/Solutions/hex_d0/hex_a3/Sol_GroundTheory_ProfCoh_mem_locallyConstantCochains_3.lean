-- Prove2me | solution 3 for GroundTheory.ProfCoh.mem_locallyConstantCochains
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:43:26.186038+00:00
-- url     : https://prove2.me/submissions/55093aca-9fc5-4180-ba99-b792c80d00da

import Mathlib
import Definitions.hex_ed.hex_d8.Def_GroundTheory_ProfiniteCohomology_DiscreteModules_IsDiscreteRepIffForallExistsOpenNormalSubgroup
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G]
theorem solution (A : Rep.{u} k G) {n : ℕ} (f : (Fin n → G) → A) :
    f ∈ locallyConstantCochains A n ↔ IsLocallyConstant f := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
