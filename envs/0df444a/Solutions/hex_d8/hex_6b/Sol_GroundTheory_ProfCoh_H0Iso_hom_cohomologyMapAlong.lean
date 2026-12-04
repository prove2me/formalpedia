-- Prove2me | solution 1 for GroundTheory.ProfCoh.H0Iso_hom_cohomologyMapAlong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:36.666298+00:00
-- url     : https://prove2.me/submissions/81da83b7-3667-4884-a64b-6915bb31e0c0

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Theorems.hex_b2.hex_77.Thm_GroundTheory_ProfCoh_H0Iso_hom_cohomology_class_zero
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa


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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B] (φ : H →* G)
  (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : cohomology A 0) :
    (((H0Iso B).hom.hom ((cohomologyMapAlong φ hφ f 0).hom x) : B.ρ.invariants) : B) =
      f.hom (((H0Iso A).hom.hom x : A.ρ.invariants) : A) := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective A 0 x
  rw [cohomologyMapAlong_cohomologyπ, H0Iso_hom_cohomology_class_zero, H0Iso_hom_cohomology_class_zero,
    cochainOf_cocycleι_cocyclesMapAlong]
  change f.hom (cochainOf A (cocycleι A 0 z) (⇑φ ∘ Fin.elim0)) = _
  rw [Subsingleton.elim (⇑φ ∘ Fin.elim0) Fin.elim0]
end GroundTheory.ProfCoh
