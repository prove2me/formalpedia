-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_cohomology_of_bijective_nsmul_ulift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:28.281682+00:00
-- url     : https://prove2.me/submissions/460137bb-b373-4f44-9c63-6c94a7fd60e6

import Mathlib
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_4b.hex_d1.Def_GroundTheory_ProfiniteCohomology_GaloisModules_CoeGalRootsOfUnityHomApply
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_bd.hex_f8.Def_GroundTheory_ProfiniteCohomology_TorsionDualDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_c7.hex_2e.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_DivisorModule
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_80.hex_69.Thm_GroundTheory_ProfCoh_cohomologyMap_nsmul_id_apply
import Theorems.hex_b1.hex_78.Thm_GroundTheory_ProfCoh_isTorsion_cohomology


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
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (M : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep M]
    (hM : ∀ n : ℕ, n ≠ 0 → Function.Bijective (fun m : M.V => n • m)) {n : ℕ} (hn : 1 ≤ n) :
    IsZero (cohomology M n) := by
  refine @ModuleCat.isZero_of_subsingleton _ _ _ ⟨fun x y => ?_⟩
  suffices h : ∀ x : cohomology M n, x = 0 by rw [h x, h y]
  intro x
  obtain ⟨m, hm, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isTorsion_cohomology M hn x)
  have hiso : IsIso (m • 𝟙 M) := by
    let : Module (ULift.{0} ℤ) M.V := M.hV2
    have hb : Function.Bijective (m • 𝟙 M).hom := by
      have : ⇑(m • 𝟙 M).hom = fun a : M.V => m • a := funext fun a => nsmul_id_hom_apply M m a
      rw [this]
      exact hM m hm.ne'
    have he : (Rep.mkIso ((m • 𝟙 M).hom.ofBijective hb)).hom = m • 𝟙 M := Rep.hom_ext rfl
    rw [← he]
    infer_instance
  have hinj : Function.Injective (cohomologyMap (m • 𝟙 M) n).hom := by
    have hH : IsIso (cohomologyMap (m • 𝟙 M) n) :=
      ⟨cohomologyMap (inv (m • 𝟙 M)) n, by rw [← cohomologyMap_comp, IsIso.hom_inv_id,
        cohomologyMap_id], by rw [← cohomologyMap_comp, IsIso.inv_hom_id, cohomologyMap_id]⟩
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  rw [map_zero, cohomologyMap_nsmul_id_apply]
  exact hx
end GroundTheory.ProfCoh
