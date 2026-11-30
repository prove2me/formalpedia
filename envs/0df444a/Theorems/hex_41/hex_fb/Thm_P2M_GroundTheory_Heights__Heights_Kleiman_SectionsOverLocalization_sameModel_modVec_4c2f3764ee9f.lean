-- Prove2me | Theorems.hex_41.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:16.438893+00:00
-- url     : https://prove2.me/theorems/41fb08fd-126e-59b0-bf21-479239bd4304
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model mod Vec 4c2f3764ee9f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model mod Vec 4c2f37
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model mod Vec 4c2f3764ee9f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model mod Vec 4c2f3764ee9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L129-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L129-L144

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f (h : RestrictionPointsAll.Statement) {S : Type} [CommRing S] {K : Type} {ι : K → Type}
    {K' : Type} {ι' : K' → Type} {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω)
    (hyy' : modelPts S y = modelPts S y')
    (c : ∀ k, ι k) (p : Ideal (chartRingOver S y c)) [p.IsPrime] (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (c' : ∀ k, ι' k) (p' : Ideal (chartRingOver S y' c')) [p'.IsPrime] (hc' : ∀ k, y' ⟨k, c' k⟩ ≠ 0)
    (hloc : locIn (chartRingOver S y' c') p' = locIn (chartRingOver S y c) p)
    (φ : ResField S y c p ≃ₐ[S] ResField S y' c' p')
    (himg : ∀ z ≤ locIn (chartRingOver S y c) p, φ '' resImage S y c p z = resImage S y' c' p' z) :
    modelPts S (fun q => φ (modVec S y c p q)) = modelPts S (modVec S y' c' p') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sameModel_modVec» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_modVec_4c2f3764ee9f
