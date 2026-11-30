-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieExact.exists_lift_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:34.796973+00:00
-- url     : https://prove2.me/submissions/1526c2e8-2ce1-468e-acca-ad3dd1d8dd86

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_ce.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionTangentExact
import Theorems.hex_f8.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_LieExact_ker_fst_isNilpotent
import Theorems.hex_f8.hex_6f.Thm_GlobalTheory_exists_isAffineOpen_pair
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_exists_lift_of_smooth_of_isAffineOpen
import Theorems.hex_89.hex_25.Thm_GlobalTheory_range_subset_opens_of_isLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieExact
namespace GlobalTheory.CompanionTheory.Ar.LieExact
theorem _root_.solution {X S : Scheme.{0}} (f : X ⟶ S) [Smooth f] (A : Type) [Field A]
    (s : Spec (CommRingCat.of (DualNumber A)) ⟶ S) (x₀ : Spec (CommRingCat.of A) ⟶ X)
    (h : x₀ ≫ f = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom) ≫ s) :
    ∃ x : Spec (CommRingCat.of (DualNumber A)) ⟶ X,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom) ≫ x = x₀ ∧ x ≫ f = s := by
  let π : CommRingCat.of (DualNumber A) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom
  have hloc : IsLocalHom π.hom := ⟨fun b hb => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hb⟩
  obtain ⟨U, V, hU, hV, hVU, -, hxV⟩ :=
    GlobalTheory.exists_isAffineOpen_pair f (x₀ (IsLocalRing.closedPoint (CommRingCat.of A))) (O := ⊤) trivial
  refine GlobalTheory.exists_lift_of_smooth_of_isAffineOpen f hU hV hVU π s x₀ h
    (GlobalTheory.range_subset_opens_of_isLocalRing s ?_) (GlobalTheory.range_subset_opens_of_isLocalRing x₀ hxV) ?_
  · have e : f (x₀ (IsLocalRing.closedPoint (CommRingCat.of A))) =
        s (Spec.map π (IsLocalRing.closedPoint (CommRingCat.of A))) :=
      congr($h (IsLocalRing.closedPoint (CommRingCat.of A)))
    rw [← Spec_closedPoint (f := π), ← e]
    exact hVU hxV
  · intro R B _ _ _ _ _ _ π' hπ' φ
    have hsurj : Function.Surjective π' := fun a => ⟨TrivSqZeroExt.inl a, by rw [hπ']; rfl⟩
    have hnil := ker_fst_isNilpotent π' (fun b => by rw [hπ']; rfl)
    exact ⟨Algebra.FormallySmooth.liftOfSurjective φ π' hsurj hnil,
      Algebra.FormallySmooth.comp_liftOfSurjective φ π' hsurj hnil⟩
end GlobalTheory.CompanionTheory.Ar.LieExact
