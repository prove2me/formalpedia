-- Prove2me | solution 1 for GlobalTheory.grauert_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:47.499161+00:00
-- url     : https://prove2.me/submissions/a89f377d-8e90-46e5-b68f-f178e71cd9a4

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_Semicont_exists_homology_retract
import Theorems.hex_2a.hex_35.Thm_GlobalTheory_Semicont_nonempty_homology_equiv
import Theorems.hex_76.hex_84.Thm_GlobalTheory_exists_map_homology_iso
import Theorems.hex_c9.hex_c3.Thm_GlobalTheory_exists_generalizedInverse_of_isLocallyConstant
import Theorems.hex_1d.hex_58.Thm_GlobalTheory_preservesHomologyOf_of_isLocallyConstant
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open CategoryTheory Limits Semicont
universe v u w
variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
namespace GlobalTheory
theorem _root_.solution [IsReduced R] (K : HomologicalComplex (ModuleCat.{v} R) c)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)] (i : ι)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        c).obj K).homology i)) :
    Module.Finite R (K.homology i) ∧ Module.Projective R (K.homology i) ∧
    ∀ (S : Type w) [CommRing S] (φ : R →+* S),
      ∃ e : (ModuleCat.extendScalars φ).obj (K.homology i) ≅
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).homology i,
        (ModuleCat.extendScalars φ).map (K.homologyπ i) ≫ e.hom =
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).liftCycles
            ((ModuleCat.extendScalars φ).map (K.iCycles i)) (c.next i) rfl
            (map_iCycles_d _ K i _) ≫
          (((ModuleCat.extendScalars φ).mapHomologicalComplex c).obj K).homologyπ i := by
  obtain ⟨⟨u, hu⟩, s, hs⟩ := exists_generalizedInverse_of_isLocallyConstant K i h
  obtain ⟨j, ρ, hρ⟩ := exists_homology_retract (K.d (c.prev i) i).hom (K.d i (c.next i)).hom
    (congrArg ModuleCat.Hom.hom (K.sc i).zero) u.hom (congrArg ModuleCat.Hom.hom hu)
    s.hom (congrArg ModuleCat.Hom.hom hs)
  obtain ⟨e⟩ := nonempty_homology_equiv (K.sc i)
  have h1 := Module.Finite.of_surjective ρ (RightInverse.surjective (g := j) (LinearMap.congr_fun hρ))
  have h2 := Module.Projective.of_split j ρ hρ
  refine ⟨@Module.Finite.equiv _ _ _ _ _ _ _ _ h1 e.symm,
    @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ h2 e.symm, fun S _ φ => ?_⟩
  have := (preservesHomologyOf_of_isLocallyConstant K i h (ModuleCat.extendScalars φ)).1
  exact exists_map_homology_iso _ K i
end GlobalTheory
