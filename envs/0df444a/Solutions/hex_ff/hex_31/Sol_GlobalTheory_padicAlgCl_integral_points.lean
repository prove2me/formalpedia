-- Prove2me | solution 1 for GlobalTheory.padicAlgCl_integral_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:11:08.880304+00:00
-- url     : https://prove2.me/submissions/37a6f9a9-e55b-451a-83aa-db9df11f4558

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Theorems.hex_71.hex_43.Thm_GlobalTheory_isLocalHom_integralClosureToPadicAlgClIntegers
import Theorems.hex_27.hex_24.Thm_GlobalTheory_exists_factor_integralClosure_of_finiteType
import Theorems.hex_a1.hex_3d.Thm_GlobalTheory_exists_affineOpen_factor_of_isLocalRing
import Theorems.hex_8b.hex_3e.Thm_GlobalTheory_exists_padic_point_scheme
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_exists_prime_residueField_eq_zero
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_finiteType_int_sections
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π] (z : X),
      IsClosed ({z} : Set X) → ∀ U : X.Opens, (U : Set X).Nonempty →
        ∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ X),
          y (cPt p) = z ∧ Set.range (gPt p ≫ y) ⊆ U) ∧
    (∀ (X : Scheme.{0}) (π : X ⟶ Sp ℤ) [LocallyOfFiniteType π] (p : ℕ) [Fact p.Prime]
      (y : Sp (OO p) ⟶ X), ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p),
        FiniteDimensional ℚ_[p] K₀ ∧ ∀ K : IntermediateField ℚ_[p] (PadicAlgCl p), K₀ ≤ K →
          ∃ (j : integralClosure ℤ_[p] K →+* OO p) (y₀ : Sp (integralClosure ℤ_[p] K) ⟶ X),
            (∀ x, ((j x : OO p) : PadicAlgCl p) = ((x : K) : PadicAlgCl p)) ∧ IsLocalHom j ∧
              spMap j ≫ y₀ = y) := by
  refine ⟨fun X _ π _ _ z hz U hU => ?_, fun X π _ p _ y => ?_⟩
  · obtain ⟨p, hp, hpz⟩ := exists_prime_residueField_eq_zero π hz
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨K, hK, y, hy, hyU, -⟩ := exists_padic_point_scheme π hz hpz U hU
    haveI := isLocalHom_integralClosureToPadicAlgClIntegers K
    refine ⟨p, inferInstance, spMap (integralClosureToPadicAlgClIntegers K) ≫ y, ?_, ?_⟩
    · refine (Scheme.Hom.comp_apply _ _ _).trans ((congrArg y ?_).trans hy)
      exact IsLocalRing.comap_closedPoint (integralClosureToPadicAlgClIntegers K)
    · rintro _ ⟨x, rfl⟩
      rw [← Category.assoc, Scheme.Hom.comp_apply]
      have key : spMap (integralClosureToPadicAlgClIntegers K) ((gPt p) x) =
          genericPoint (Sp (integralClosure ℤ_[p] K)) := by
        rw [genericPoint_eq_bot_of_affine]
        apply PrimeSpectrum.ext
        apply le_antisymm _ bot_le
        intro a ha
        have ha' : ((a : K) : PadicAlgCl p) ∈ (x : PrimeSpectrum (PadicAlgCl p)).asIdeal := ha
        haveI := (x : PrimeSpectrum (PadicAlgCl p)).isPrime
        rw [Ideal.eq_bot_of_prime (x : PrimeSpectrum (PadicAlgCl p)).asIdeal,
          Ideal.mem_bot] at ha'
        exact Subtype.ext (Subtype.ext ha')
      rw [Scheme.Hom.comp_apply, key]
      exact hyU
  · obtain ⟨V, hV, φ, rfl⟩ := exists_affineOpen_factor_of_isLocalRing y
    haveI := finiteType_int_sections π hV
    obtain ⟨K₀, hK₀, H⟩ := exists_factor_integralClosure_of_finiteType φ.hom
    refine ⟨K₀, hK₀, fun K hK => ?_⟩
    obtain ⟨ψ, hψ⟩ := H K hK
    refine ⟨integralClosureToPadicAlgClIntegers K,
      Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, fun _ => rfl,
      isLocalHom_integralClosureToPadicAlgClIntegers K, ?_⟩
    rw [← Category.assoc]
    congr 1
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
    ext a
    exact congrArg (fun f => ((f a : OO p) : PadicAlgCl p)) hψ
end GlobalTheory
