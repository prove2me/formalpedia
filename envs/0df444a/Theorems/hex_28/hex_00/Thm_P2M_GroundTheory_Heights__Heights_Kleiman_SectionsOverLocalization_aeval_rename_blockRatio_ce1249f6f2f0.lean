-- Prove2me | Theorems.hex_28.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:54.333537+00:00
-- url     : https://prove2.me/theorems/28004e7c-bb59-5605-a784-2607c0344b3d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval rename block Ratio ce1249f6f2f0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval rename block
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval rename block Ratio ce1249f6f2f0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval rename block Ratio ce1249f6f2f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartRingBlockVecIff.lean#L30-L36

import Mathlib
import Definitions.hex_1e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisTail
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_cb.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartRingBlockVecIff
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0 {S : Type} [CommRing S] {K : Type} {ι : K → Type} {L : Type} [Field L]
    [Algebra S L] (z : (Σ k, ι k) → L) (k₀ : K) (c : ∀ k, ι k) (P : MvPolynomial (Σ _ : Unit, ι k₀) S) :
    aeval (fun p => z p / z ⟨p.1, c p.1⟩)
        (rename (fun v : (Σ _ : Unit, ι k₀) => (⟨k₀, v.2⟩ : Σ k, ι k)) P) =
      aeval (fun v : (Σ _ : Unit, ι k₀) => z ⟨k₀, v.2⟩ / z ⟨k₀, c k₀⟩) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_rename_blockRatio» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_rename_blockRatio_ce1249f6f2f0
