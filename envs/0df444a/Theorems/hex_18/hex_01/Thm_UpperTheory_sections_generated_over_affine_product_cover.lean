-- Prove2me | Theorems.hex_18.hex_01.Thm_UpperTheory_sections_generated_over_affine_product_cover
-- name    : UpperTheory.sections_generated_over_affine_product_cover
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:26.966065+00:00
-- url     : https://prove2.me/theorems/1801d142-cf15-5322-ad92-7558c5d52372
-- title:
--   Upper Theory: sections generated over affine product cover
-- statement:
--   The Upper Theory construction uses the sections generated over affine product cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SectionsGeneratedOverAffineProductCover.lean#L10-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/SectionsGeneratedOverAffineProductCover.lean#L10-L92

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_45.hex_83.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupUniversal
import Definitions.hex_e0.hex_e1.Def_Development_AutomorphicArithmetic_WhittakerHecke_SectionsGeneratedOverAffineProductCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor FunctorialResolution.Blowup
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

theorem UpperTheory.sections_generated_over_affine_product_cover :
    ∀ {S Z P W : Scheme.{0}} [IsAffine S] (p : Z ⟶ S) (q : P ⟶ S) (π : W ⟶ Z) (f : W ⟶ P)
        (h : π ≫ p = f ≫ q) {α β : Type} (U : α → Z.Opens) (D : β → P.Opens),
        (∀ a, IsAffineOpen (U a)) → (∀ b, IsAffineOpen (D b)) → iSup U = ⊤ → iSup D = ⊤ →
        ∀ (V : α → β → W.Opens), (∀ a b, IsAffineOpen (V a b)) →
        ∀ (eV : ∀ a b, V a b = π ⁻¹ᵁ U a ⊓ f ⁻¹ᵁ D b),
        (∀ a b (s : Γ(W, V a b)), s ∈ Subring.closure
          (Set.range (π.appLE (U a) (V a b) ((eV a b).le.trans inf_le_left)).hom ∪
           Set.range (f.appLE (D b) (V a b) ((eV a b).le.trans inf_le_right)).hom)) →
        IsClosedImmersion (pullback.lift π f h : W ⟶ pullback p q) := by sorry
