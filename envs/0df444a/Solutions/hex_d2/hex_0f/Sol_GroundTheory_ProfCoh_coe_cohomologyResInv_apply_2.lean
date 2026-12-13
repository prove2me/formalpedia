-- Prove2me | solution 2 for GroundTheory.ProfCoh.coe_cohomologyResInv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:37.109259+00:00
-- url     : https://prove2.me/submissions/be1228a9-8f69-4382-8c55-4ed8c46ebe95

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
theorem solution (h : cohomology A 1) :
    (cohomologyResInv A N h : cohomology (Rep.res N.subtype A) 1) = (cohomologyRes A N 1).hom h := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold cohomology; try unfold Rep.res; try unfold N.subtype; first | rfl | simp_all | ring | omega | grind | aesop)
