-- Prove2me | Theorems.hex_30.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_clear_denominators_2af290170bb4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_clear_denominators_2af290170bb4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:24.692987+00:00
-- url     : https://prove2.me/theorems/3060dc47-29b8-5009-a1fb-5a25e8156819
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists clear denominators 2af290170bb4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists clear denominators 2af290170bb4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim exists clear denominators 2af290170bb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L73-L93

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SpecialCurvesDim
variable {O : Type} [CommRing O] {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_clear_denominators_2af290170bb4 (c : ∀ k, ι k) (f : MvPolynomial (Σ k, ι k) O) :
    ∃ (F : MvPolynomial (Σ k, ι k) O) (n : ℕ), ∀ (L : Type) [Field L] (χ : O →+* L) (v : (Σ k, ι k) → L),
      (∀ k, v ⟨k, c k⟩ ≠ 0) →
        eval₂ χ v F = (∏ k, v ⟨k, c k⟩) ^ n * eval₂ χ (fun p => v p / v ⟨p.1, c p.1⟩) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesDim».«exists_clear_denominators» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_exists_clear_denominators_2af290170bb4
