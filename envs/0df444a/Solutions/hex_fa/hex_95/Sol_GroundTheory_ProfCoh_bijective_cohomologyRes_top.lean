-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_cohomologyRes_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:44.399929+00:00
-- url     : https://prove2.me/submissions/e3c2f601-7058-44a8-8540-fcefea560562

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_8a.hex_49.Thm_GroundTheory_ProfCoh_bijective_cohomologyMapAlong_of_mulEquiv
import Theorems.hex_60.hex_6f.Thm_GroundTheory_ProfCoh_continuous_topOpenSubgroupEquiv
import Theorems.hex_04.hex_d5.Thm_GroundTheory_ProfCoh_continuous_topOpenSubgroupEquiv_symm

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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {k : Type u} [CommRing k] (A : Rep.{u} k G) [IsDiscreteRep A]
    (m : ℕ) : Function.Bijective (cohomologyRes A ((⊤ : OpenSubgroup G) : Subgroup G) m).hom :=
  bijective_cohomologyMapAlong_of_mulEquiv (A := A)
    (B := Rep.res ((⊤ : OpenSubgroup G) : Subgroup G).subtype A) topOpenSubgroupEquiv
    continuous_topOpenSubgroupEquiv continuous_topOpenSubgroupEquiv_symm (𝟙 _)
    (Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩) (fun _ => rfl) (fun _ => rfl) m
end GroundTheory.ProfCoh
