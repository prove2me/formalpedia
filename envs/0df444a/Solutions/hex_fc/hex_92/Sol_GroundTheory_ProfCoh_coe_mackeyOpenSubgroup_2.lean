-- Prove2me | solution 2 for GroundTheory.ProfCoh.coe_mackeyOpenSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.810965+00:00
-- url     : https://prove2.me/submissions/87ec4e8d-86b5-44af-b610-00707ec6c8fe

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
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
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (V : OpenSubgroup G) {ι} (hι : Continuous ι)
theorem solution (x : G) :
    (mackeyOpenSubgroup V hι x : Subgroup H) = mackeySubgroup (V : Subgroup G) ι x := by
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
  | (try unfold Subgroup; first | rfl | simp_all | ring | omega | grind | aesop)
