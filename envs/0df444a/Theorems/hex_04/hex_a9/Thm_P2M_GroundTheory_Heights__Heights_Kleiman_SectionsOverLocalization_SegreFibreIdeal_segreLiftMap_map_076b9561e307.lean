-- Prove2me | Theorems.hex_04.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_segreLiftMap_map_076b9561e307
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_segreLiftMap_map_076b9561e307
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:01.051949+00:00
-- url     : https://prove2.me/theorems/04a9fd79-29a4-5642-8de9-7abe89635146
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal segre Lift Map map 076b9561e307: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre F
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal segre Lift Map map 076b9561e307 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Fibre Ideal segre Lift Map map 076b9561e307 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftMapMap.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftMapMap.lean#L41-L51

import Mathlib
import Definitions.hex_63.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideSide
import Definitions.hex_ce.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftMapMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreFibreIdeal
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_segreLiftMap_map_076b9561e307 (F : Type) [Field F] (φ : O →+* F) (W : Ideal (MRing ι F)) :
    (segreLiftMap ι F W).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom ((Ideal.Quotient.mk W).comp (MvPolynomial.map φ))).comp (theta ι O) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreFibreIdeal».«segreLiftMap_map» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreFibreIdeal_segreLiftMap_map_076b9561e307
