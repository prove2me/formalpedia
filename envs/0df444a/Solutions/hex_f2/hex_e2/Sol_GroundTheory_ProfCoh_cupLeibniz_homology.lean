-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupLeibniz_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:08:36.327611+00:00
-- url     : https://prove2.me/submissions/638cb401-1bec-4041-b6cd-2278da7046cc

import Mathlib
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_4b.hex_fd.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CupLeibniz
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_0b.hex_04.Thm_P2M_GroundTheory_ProfCoh_cupPairing_cohomology__b6b01cd09a90
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) {r s n : ℕ} (h : r + s = n) (x : cohomology A r)
    (y : cohomology B s) : (cupLeibniz μ).homology h x y = cupPairing μ h x y := by
  obtain ⟨x, rfl⟩ := homologyπ_hom_surjective _ r x
  obtain ⟨y, rfl⟩ := homologyπ_hom_surjective _ s y
  refine ((cupLeibniz μ).homology_homologyπ h x y).trans ?_
  refine Eq.trans ?_ (cupPairing_cohomologyπ μ h x y).symm
  congr 1
  apply iCycles_hom_injective
  rw [LeibnizPairing.iCycles_cycles, iCycles_cyclesMap_apply]
  exact congrArg ((cochainsMap μ).f n).hom (cocycleι_cupCocycles h x y).symm
end GroundTheory.ProfCoh
