-- Prove2me | solution 1 for GroundTheory.ProfCoh.compactCohomology_exact_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:38:17.623442+00:00
-- url     : https://prove2.me/submissions/5e0093ea-9e0b-4ae5-b8a6-e9ab557227cf

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Theorems.hex_cb.hex_7e.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_homology_exact__4c91b0b7bf6d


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
variable (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    (ShortComplex.mk _ _ (globalToLocal_localToCompact φ A Aᵥ a n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (mappingCoconeNat.homology_exact₁ (localRes φ A Aᵥ a) n)
  exact ShortComplex.isoMk (Iso.refl _) (localCohomologyIso Aᵥ n) (Iso.refl _)
    ((Category.id_comp _).trans (homologyMap_localRes_localCohomologyIso_hom φ A Aᵥ a n).symm)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
end GroundTheory.ProfCoh
