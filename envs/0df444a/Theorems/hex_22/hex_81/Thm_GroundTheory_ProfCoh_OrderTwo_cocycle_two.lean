-- Prove2me | Theorems.hex_22.hex_81.Thm_GroundTheory_ProfCoh_OrderTwo_cocycle_two
-- name    : GroundTheory.ProfCoh.OrderTwo.cocycle_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:56:13.280165+00:00
-- url     : https://prove2.me/theorems/2281a531-dd4a-5eef-b907-83c5b78afb94
-- title:
--   Order Two: cocycle two
-- statement:
--   The Order Two construction uses the cocycle two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L113-L117

import Mathlib
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_5f.hex_6d.Def_GroundTheory_ProfiniteCohomology_RealPlaces_OrderTwo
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
open CategoryTheory groupCohomology
open GroundTheory.ProfCoh.OrderTwo
variable {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} k G) [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.OrderTwo.cocycle_two (z : _root_.GroundTheory.ProfCoh.cocycles A 2) (g h j : G) :
    A.ρ g (cochainOf A (cocycleι A 2 z) ![h, j]) - cochainOf A (cocycleι A 2 z) ![g * h, j] +
      cochainOf A (cocycleι A 2 z) ![g, h * j] - cochainOf A (cocycleι A 2 z) ![g, h] = 0 := by sorry
