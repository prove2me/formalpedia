-- Prove2me | solution 1 for GlobalTheory.exists_grCube_twistedSections_hom_secCube_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:41:54.122382+00:00
-- url     : https://prove2.me/submissions/fc420ab8-8fe9-41e0-9724-0773daafc661

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToChartsStatement
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_4a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsTwistedSectionsCubeBijective
import Theorems.hex_23.hex_24.Thm_GlobalTheory_twistedSumRestrict_of
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_twistedSumRestrict_comp
import Theorems.hex_31.hex_76.Thm_GlobalTheory_GrSum_isGradedMap_map
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_T_twistedSections_localise_to_charts
import Theorems.hex_10.hex_2d.Thm_GlobalTheory_exists_grCube_hom_bijective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (H : LB Y) (m : ℕ) (s : Fin (m + 1) → LB.Sec H) (M : LB Y), H.IsLB → M.IsLB → VeryAmpleBy f H s → ∀ (hx : ∀ V : Y.Opens, OperatorsCommute (ι := Fin (m + 1)) (A := fun t => SecOnR f (tw M H t) V) fun i t => SecOnR.mulSec f M t (s i) V) (t : ℤ), ∃ φ : grCube (Fin (m + 1)) (GrSum.grading (hx ⊤)) t ⟶ secCube f (tw M H t) (fun i => nonzeroLocus (s i)), ∀ I, Function.Bijective (φ.app I).hom := by
  intro R _ Y f H m s M hH hM hva hx
  have hloc := GlobalTheory.T.twistedSections_localise_to_charts R Y f H m s M hH hM hva hx
  refine GlobalTheory.exists_grCube_hom_bijective (Fin (m + 1)) R (GrSum (hx ⊤)) (GrSum.grading (hx ⊤))
    (fun t => secCube f (tw M H t) fun i => nonzeroLocus (s i))
    (fun i t => secCubeMul f M _ t (s i)) (fun I => hx (⨅ i ∈ I, nonzeroLocus (s i)))
    (fun I => twistedSumRestrict hx (le_top : (⨅ i ∈ I, nonzeroLocus (s i)) ≤ ⊤))
    (fun I => GrSum.isGradedMap_map _ _ _ _) (fun I J h n y a e => ?_)
    (fun I i hi t => SecOnR.mulSec_bijective f t (s i) (biInf_le (fun i => nonzeroLocus (s i)) hi))
    (fun I n y hy e => ?_) (fun I t a => ?_)
  · have h' := iInf_le_iInf_of_subset (fun i => nonzeroLocus (s i)) h
    exact (twistedSumRestrict_comp hx le_top h' y).symm.trans
      ((congrArg (twistedSumRestrict hx h') e).trans (twistedSumRestrict_of hx h' n a))
  · obtain ⟨a, rfl⟩ := hy
    refine (hloc I).1 n a (GrSum.of_injective (hx _) n ?_)
    exact ((twistedSumRestrict_of hx le_top n a).symm.trans e).trans (map_zero _).symm
  · obtain ⟨k, t', b, hb⟩ := (hloc I).2 t a
    exact ⟨k, GrSum.of (hx ⊤) t' b, (twistedSumRestrict_of hx le_top t' b).trans hb⟩
end GlobalTheory
