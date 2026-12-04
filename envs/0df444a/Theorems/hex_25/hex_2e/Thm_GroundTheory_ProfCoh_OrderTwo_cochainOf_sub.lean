-- Prove2me | Theorems.hex_25.hex_2e.Thm_GroundTheory_ProfCoh_OrderTwo_cochainOf_sub
-- name    : GroundTheory.ProfCoh.OrderTwo.cochainOf_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:56:03.209001+00:00
-- url     : https://prove2.me/theorems/252ed872-f668-5f05-a555-7db3b74cbd4d
-- title:
--   Order Two: cochain Of sub
-- statement:
--   The Order Two construction uses the cochain Of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/OrderTwo.lean#L103-L105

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

theorem GroundTheory.ProfCoh.OrderTwo.cochainOf_sub {i : ℕ} (a b : (cochainsComplex A).X i) :
    cochainOf A (a - b) = cochainOf A a - cochainOf A b := by sorry
