-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_whiskerRight_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:37:36.008249+00:00
-- url     : https://prove2.me/submissions/d5645d2f-b5de-42ca-9218-fc75d732a559

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Theorems.hex_ae.hex_f1.Thm_GroundTheory_ProfCoh_cohomologyMap_tensorHom_cup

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
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A A' B B' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] {p q n : ℕ}
omit [TopologicalSpace H] [IsTopologicalGroup H]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A ⟶ A') (h : p + q = n) (x : cohomology A p)
    (y : cohomology B q) :
    cohomologyMap (f ▷ B) n (cup h x y) = cup h (cohomologyMap f p x) y := by
  have := cohomologyMap_tensorHom_cup f (𝟙 B) h x y
  rwa [cohomologyMap_id, tensorHom_id] at this
end GroundTheory.ProfCoh
