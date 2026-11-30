-- Prove2me | solution 1 for GlobalTheory.semicontinuity_finite_projective_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:35:39.532984+00:00
-- url     : https://prove2.me/submissions/184b6d26-8cc9-446c-88cd-17c56b86d184

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_34.hex_e8.Thm_GlobalTheory_finite_homology_extendScalars
import Theorems.hex_a5.hex_ef.Thm_GlobalTheory_upperSemicontinuous_finrank_homology_fiber
import Theorems.hex_d1.hex_25.Thm_GlobalTheory_isLocallyConstant_sum_range_finrank_homology_fiber
import Theorems.hex_dd.hex_8b.Thm_GlobalTheory_grauert_homology
import Theorems.hex_e5.hex_d9.Thm_GlobalTheory_ker_free_of_valuationRing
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
theorem _root_.solution (K : CochainComplex (ModuleCat.{v} R) ℕ)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Projective R (K.X i)]
    (n : ℕ) (hn : ∀ i, n < i → IsZero (K.X i)) :
    (∀ (i : ℕ) (p : PrimeSpectrum R), Module.Finite p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        _).obj K).homology i)) ∧
    (∀ i : ℕ, UpperSemicontinuous fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
        _).obj K).homology i)) ∧
    (IsLocallyConstant fun p : PrimeSpectrum R => ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
      finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          _).obj K).homology i)) ∧
    (∀ i : ℕ, IsReduced R →
      (IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
        ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
          _).obj K).homology i)) →
      Module.Finite R (K.homology i) ∧ Module.Projective R (K.homology i) ∧
      ∀ (S : Type u) [CommRing S] (φ : R →+* S),
        ∃ e : (ModuleCat.extendScalars φ).obj (K.homology i) ≅
            (((ModuleCat.extendScalars φ).mapHomologicalComplex _).obj K).homology i,
          (ModuleCat.extendScalars φ).map (K.homologyπ i) ≫ e.hom =
            (((ModuleCat.extendScalars φ).mapHomologicalComplex _).obj K).liftCycles
              ((ModuleCat.extendScalars φ).map (K.iCycles i)) _ rfl
              (map_iCycles_d _ K i _) ≫
            (((ModuleCat.extendScalars φ).mapHomologicalComplex _).obj K).homologyπ i) ∧
    (∀ [IsDomain R] [ValuationRing R],
      Module.Finite R (LinearMap.ker (K.d 0 1).hom) ∧ Module.Free R (LinearMap.ker (K.d 0 1).hom) ∧
      (∃ N : Submodule R (K.X 0), IsCompl (LinearMap.ker (K.d 0 1).hom) N) ∧
      Bijective (LinearMap.tensorKer (FractionRing R) (FractionRing R) (K.d 0 1).hom) ∧
      Injective (LinearMap.tensorKer (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R)
        (K.d 0 1).hom)) :=
  ⟨fun i _ => finite_homology_extendScalars K i _,
    upperSemicontinuous_finrank_homology_fiber K,
    isLocallyConstant_sum_range_finrank_homology_fiber K n hn,
    fun i _ h => grauert_homology K i h,
    ker_free_of_valuationRing (FractionRing R) _⟩
end GlobalTheory
