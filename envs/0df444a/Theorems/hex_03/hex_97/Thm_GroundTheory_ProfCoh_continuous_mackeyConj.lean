-- Prove2me | Theorems.hex_03.hex_97.Thm_GroundTheory_ProfCoh_continuous_mackeyConj
-- name    : GroundTheory.ProfCoh.continuous_mackeyConj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:50:33.250472+00:00
-- url     : https://prove2.me/theorems/0397b8e2-4857-50e4-a781-b058b832b385
-- title:
--   Prof Coh: continuous mackey Conj
-- statement:
--   The Prof Coh construction uses the continuous mackey Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean#L98-L100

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

theorem GroundTheory.ProfCoh.continuous_mackeyConj (x : G) : Continuous (mackeyConj (V : Subgroup G) ι x) := by sorry
