-- Prove2me | Theorems.hex_14.hex_cc.Thm_UpperTheory_exists_affineBlowup_coordinate_chart_cover
-- name    : UpperTheory.exists_affineBlowup_coordinate_chart_cover
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:57.086048+00:00
-- url     : https://prove2.me/theorems/14cced19-9384-40be-9d6c-89f18080a045
-- title:
--   Upper Theory: exists affine Blowup coordinate chart cover
-- statement:
--   The Upper Theory construction uses the exists affine Blowup coordinate chart cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsAffineBlowupCoordinateChartCover.lean#L44-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsAffineBlowupCoordinateChartCover.lean#L44-L88

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_bd.hex_b0.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsAffineBlowupCoordinateChartCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup FunctorialResolution.EmbeddedResolution

theorem UpperTheory.exists_affineBlowup_coordinate_chart_cover :
    ∀ (A : Type) [CommRing A] (D : ℕ),
        ∃ (c : Fin D → (Spec (CommRingCat.of (MvPolynomial (Fin D) A)) ⟶
            affineBlowup (coordIdeal A (Finset.univ : Finset (Fin D))))) (_ : ∀ j, IsOpenImmersion (c j)),
          (∀ j, c j ≫ AffineBlowup.toSpec (coordIdeal A (Finset.univ : Finset (Fin D))) =
            Spec.map (CommRingCat.ofHom (coordBlowupSubst A Finset.univ j).toRingHom)) ∧
          (⨆ j, (c j).opensRange = ⊤) ∧
          ∀ j k, c j ⁻¹ᵁ (c k).opensRange =
            PrimeSpectrum.basicOpen (if k = j then (1 : MvPolynomial (Fin D) A) else MvPolynomial.X k) := by sorry
