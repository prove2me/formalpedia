-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.two_models_common_cover_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:57.769989+00:00
-- url     : https://prove2.me/submissions/89fb2a83-63f8-4094-960f-4c6b0d6f011c

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_4b.hex_c9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwoModelsCommonCoverCompare
import Theorems.hex_02.hex_7e.Thm_PositivityTheory_UnitarySelfGeneration_tm_pull
import Theorems.hex_67.hex_12.Thm_PositivityTheory_UnitarySelfGeneration_tm_comp
import Theorems.hex_49.hex_64.Thm_PositivityTheory_UnitarySelfGeneration_tm_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O O' : Type) [CommRing O] [CommRing O'] (β : O →+* c.F) (β' : O' →+* c.F) (Y : Model Xo c β) (Y' : Model Xo c β') (g : HostAut H) (Φ : Xo.X ≅ Xo.X) (n : SABMap (twistSAB Xo.univ.t g) Xo.univ.t Φ.hom) (Z : Scheme.{0}) (π : Z ⟶ Y.X) (π' : Z ⟶ Y'.X) (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ Z) (x x' : Sp Ω ⟶ Xo.XF c), ξ ≫ π = x ≫ Y.j → ξ ≫ π' = x' ≫ Y'.j → x' ≫ pullback.fst _ _ = x ≫ pullback.fst _ _ ≫ Φ.hom → ∃ (t t' : SAB H Z) (tΩ : SAB H (Sp Ω)) (a : SABMap t Y.t π) (a' : SABMap t' Y'.t π') (m : SABMap tΩ t ξ) (m' : SABMap (twistSAB tΩ g) t' ξ) (u : SABMap tΩ Y.oF.t x) (u' : SABMap (twistSAB tΩ g) Y'.oF.t x'), m.φ ≫ a.φ = u.φ ≫ Y.m.φ ∧ m'.φ ≫ a'.φ = u'.φ ≫ Y'.m.φ ∧ u'.φ ≫ Y'.m0.toSABMap.φ = (twistMap u g).φ ≫ (twistMap Y.m0.toSABMap g).φ ≫ n.φ := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' g Φ n Z π π' Ω _ ξ x x' h1 h2 h3
  obtain ⟨t, ⟨a⟩⟩ := tm_pull Y.t π
  obtain ⟨t', ⟨a'⟩⟩ := tm_pull Y'.t π'
  obtain ⟨tΩ, ⟨u⟩⟩ := tm_pull Y.oF.t x
  obtain ⟨n1, e1⟩ := tm_comp u Y.m
  obtain ⟨m, em⟩ := tm_cancel a n1 ξ h1
  obtain ⟨n2, e2⟩ := tm_comp (twistMap Y.m0.toSABMap g) n
  obtain ⟨n3, e3⟩ := tm_comp (twistMap u g) n2
  obtain ⟨u', eu⟩ := tm_cancel Y'.m0.toSABMap n3 x' h3
  obtain ⟨n4, e4⟩ := tm_comp u' Y'.m
  obtain ⟨m', em'⟩ := tm_cancel a' n4 ξ h2
  exact ⟨t, t', tΩ, a, a', m, m', u, u', em.trans e1, em'.trans e4, by rw [eu, e3, e2]⟩
end PositivityTheory.UnitarySelfGeneration
