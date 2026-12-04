-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_compactCohomologyResMap_of_comp_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:12:16.870051+00:00
-- url     : https://prove2.me/submissions/a73b672b-3d2b-47e7-be64-84d0e06f829b

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_66.hex_0e.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_id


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {A B C C' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
  [IsDiscreteRep C']
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A ⟶ B) (g : B ⟶ A)
    (hfg : f ≫ g = 𝟙 A) (hgf : g ≫ f = 𝟙 B) (m : ℕ) :
    Function.Bijective (compactCohomologyResMap φ f m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨compactCohomologyResMap φ g m, fun x => ?_,
    fun y => ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← compactCohomologyResMap_comp, hfg,
      compactCohomologyResMap_id]
    rfl
  · rw [← ConcreteCategory.comp_apply, ← compactCohomologyResMap_comp, hgf,
      compactCohomologyResMap_id]
    rfl
end GroundTheory.ProfCoh
