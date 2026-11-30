-- Prove2me | solution 1 for PositivityTheory.Xgn.CurveExistence.chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:39:32.615141+00:00
-- url     : https://prove2.me/submissions/fdf91568-d499-4f59-923d-5cd99f4933be

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_0f.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LocalComponentsSurjective
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_28.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsCurveOfFunctionField
import Definitions.hex_b4.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueValuationRingLift
import Definitions.hex_1d.hex_e0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsPrimeDimOneAvoiding
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsCurveThroughSpecialPoint
import Theorems.hex_bd.hex_ea.Thm_PositivityTheory_Xgn_CurveExistence_alg
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CurveExistence
open IsLocalRing
namespace PositivityTheory.Xgn.CurveExistence
theorem _root_.solution {X : Scheme.{0}} {O : Type} [CommRing O] [IsLocalRing O] (s : X ⟶ Spec (CommRingCat.of O))
    [LocallyOfFiniteType s] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ β : O →+* X.presheaf.stalk x, X.fromSpecStalk x ≫ s = Spec.map (CommRingCat.ofHom β) ∧
      ∀ (D : Type) [CommRing D] [IsDomain D] (π : X.presheaf.stalk x →+* D), Function.Surjective π →
        ringKrullDim D = 1 → (∀ o ∈ maximalIdeal O, π (β o) = 0) →
        ∃ (_ : Algebra (ResidueField O) (FractionRing D)),
          (∀ o, algebraMap (ResidueField O) (FractionRing D) (residue O o) =
            algebraMap D (FractionRing D) (π (β o))) ∧
          (⊤ : IntermediateField (ResidueField O) (FractionRing D)).FG ∧
          Algebra.trdeg (ResidueField O) (FractionRing D) = 1 := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let ψ : CommRingCat.of O ⟶ Γ(X, U) := (Scheme.ΓSpecIso (CommRingCat.of O)).inv ≫ s.appLE ⊤ U le_top
  have hψ : hU.fromSpec ≫ s = Spec.map ψ := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have hft : ψ.hom.FiniteType :=
    (HasRingHomProperty.appLE @LocallyOfFiniteType s inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top).comp
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of O)).inv).2)
  refine ⟨(ψ ≫ X.presheaf.germ U x hxU).hom, ?_, fun D _ _ π hπ hd h0 => ?_⟩
  · rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU, IsAffineOpen.fromSpecStalk, Category.assoc, hψ, ← Spec.map_comp]
    rfl
  · letI : Algebra O Γ(X, U) := ψ.hom.toAlgebra
    haveI : Algebra.FiniteType O Γ(X, U) := hft
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    haveI := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hxU⟩ hx
    haveI := hU.isLocalization_stalk ⟨x, hxU⟩
    exact alg O Γ(X, U) (X.presheaf.stalk x) D (hU.primeIdealOf ⟨x, hxU⟩).asIdeal π hπ hd h0
end PositivityTheory.Xgn.CurveExistence
