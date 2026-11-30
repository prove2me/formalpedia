-- Prove2me | Theorems.hex_1d.hex_67.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:44:16.141558+00:00
-- url     : https://prove2.me/theorems/1d67fc51-c844-4532-85ab-41e9fd7a1f26
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization image res Image d20312fc37e6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization image res Image d20312fc37e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization image res Image d20312fc37e6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization image res Image d20312fc37e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L106-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L106-L127

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6 {S : Type} [CommRing S] {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime]
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime]
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p)
    (φ : ResField S y c p ≃ₐ[S] ResField S y' c' p')
    (hφ : ∀ u, φ (resMap y c p u) = resMap y' c' p' (RingEquiv.subringCongr hloc.symm u))
    (z : Subring Ω) (hz : z ≤ locIn (chartRingOver S y c) p) :
    φ '' resImage S y c p z = resImage S y' c' p' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«image_resImage» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_image_resImage_d20312fc37e6
