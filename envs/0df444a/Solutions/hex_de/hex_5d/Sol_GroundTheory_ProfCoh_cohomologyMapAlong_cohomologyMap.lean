-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:36:31.510023+00:00
-- url     : https://prove2.me/submissions/a5215f0f-1bba-41d8-af2b-f7a656e580e5

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext
import Theorems.hex_ec.hex_48.Thm_GroundTheory_ProfCoh_cohomology_induction_on
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_ef.hex_99.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Theorems.hex_c5.hex_ed.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c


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
open CategoryTheory MonoidalCategory TensorProduct
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* G)
  (hφ : Continuous φ) {p : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution {A A' : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A]
    [IsDiscreteRep A'] [IsDiscreteRep B] (f : A ⟶ A') (g : Rep.res φ A' ⟶ B)
    (w : cohomology A p) :
    cohomologyMapAlong φ hφ g p (cohomologyMap f p w) =
      cohomologyMapAlong φ hφ ((Rep.resFunctor φ).map f ≫ g) p w := by
  induction w using cohomology_induction_on with | h w => ?_
  rw [cohomologyMap_cohomologyπ, cohomologyMapAlong_cohomologyπ, cohomologyMapAlong_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cocyclesMapAlong, cochainOf_cocycleι_cocyclesMapAlong,
    cochainOf_cocycleι_cyclesMap]
  rfl
end GroundTheory.ProfCoh
