-- Prove2me | solution 1 for GlobalTheory.FibreVanishGen.subsingleton_homology_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:48:28.658613+00:00
-- url     : https://prove2.me/submissions/a0a1e06b-e764-4eb7-8d5a-9808e87edef6

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_e9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomologyVanishingSpecializes
import Theorems.hex_6c.hex_af.Thm_GlobalTheory_FibreVanishGen_liftRes_comp
import Theorems.hex_3c.hex_fe.Thm_GlobalTheory_FieldChangeInter_nonempty_homology_equiv
import Theorems.hex_60.hex_43.Thm_GlobalTheory_LogPair_SameDiv_refl
import Theorems.hex_52.hex_39.Thm_GlobalTheory_LogPair_SameDiv_symm
import Theorems.hex_2a.hex_35.Thm_GlobalTheory_Semicont_nonempty_homology_equiv
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
set_option autoImplicit false
attribute [local instance] RingHom.ker_isPrime PrimeSpectrum.isPrime
noncomputable section
open GlobalTheory GlobalTheory.FibreVanishGen
namespace GlobalTheory.FibreVanishGen
theorem _root_.solution {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℕ)
    {κ : Type} [Field κ] (g : R →+* κ) (q : ℕ) :
    Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0} g).mapHomologicalComplex _).obj K).homology q) ↔
    Subsingleton ((((ModuleCat.extendScalars.{0, 0, 0}
      (algebraMap R (RingHom.ker g).ResidueField)).mapHomologicalComplex _).obj K).homology q) := by
  set L := (RingHom.ker g).ResidueField
  set a := algebraMap R L
  letI : Algebra L κ := (liftRes g).toAlgebra
  let K' := ((ModuleCat.extendScalars.{0, 0, 0} a).mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  obtain ⟨e⟩ := FieldChangeInter.nonempty_homology_equiv (R := L) κ K' q
  have e₁ : ModuleCat.extendScalars.{0, 0, 0} g ≅
      ModuleCat.extendScalars.{0, 0, 0} a ⋙ ModuleCat.extendScalars.{0, 0, 0} (algebraMap L κ) :=
    eqToIso (congrArg _ (liftRes_comp g).symm) ≪≫ ModuleCat.extendScalarsComp a (liftRes g)
  have e₂ : ((ModuleCat.extendScalars.{0, 0, 0} g).mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅
      ((ModuleCat.extendScalars.{0, 0, 0} (algebraMap L κ)).mapHomologicalComplex _).obj K' :=
    (NatIso.mapHomologicalComplex e₁ _).app K ≪≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm.app K)
  have e₃ := ((HomologicalComplex.homologyFunctor _ _ q).mapIso e₂).toLinearEquiv
  refine Iff.trans (e₃.toEquiv.trans e.toEquiv).subsingleton_congr ?_
  constructor
  · intro h
    by_contra hV
    rw [not_subsingleton_iff_nontrivial] at hV
    exact not_nontrivial_iff_subsingleton.2 h (Module.FaithfullyFlat.lTensor_nontrivial L κ _)
  · intro h
    infer_instance
end GlobalTheory.FibreVanishGen
