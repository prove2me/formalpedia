-- Prove2me | Theorems.hex_47.hex_2c.Thm_GroundTheory_ProfCoh_isDiscreteRep_mackeyRep
-- name    : GroundTheory.ProfCoh.isDiscreteRep_mackeyRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:17.408681+00:00
-- url     : https://prove2.me/theorems/472cbaa3-59eb-5ff0-9632-932aaa68fdd2
-- title:
--   Prof Coh: is Discrete Rep mackey Rep
-- statement:
--   The Prof Coh construction uses the is Discrete Rep mackey Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L104-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L104-L106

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
include hι

theorem GroundTheory.ProfCoh.isDiscreteRep_mackeyRep (N : Rep.{u} k (V : Subgroup G)) [IsDiscreteRep N] (x : G) :
    IsDiscreteRep (mackeyRep (V : Subgroup G) ι N x) := by sorry
