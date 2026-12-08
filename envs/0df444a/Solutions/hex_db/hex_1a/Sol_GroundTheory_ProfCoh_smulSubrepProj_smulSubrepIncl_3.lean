-- Prove2me | solution 3 for GroundTheory.ProfCoh.smulSubrepProj_smulSubrepIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:07:57.693157+00:00
-- url     : https://prove2.me/submissions/6f602617-5c35-4aae-b8c7-321e409a990b

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] (M : Rep.{u} k G) (c : k)
theorem solution : smulSubrepProj M c ≫ smulSubrepIncl M c = c • 𝟙 M := by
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
  | (try unfold smulSubrepProj; try unfold smulSubrepIncl; first | rfl | ring | abel | norm_num | simp_all | grind)
