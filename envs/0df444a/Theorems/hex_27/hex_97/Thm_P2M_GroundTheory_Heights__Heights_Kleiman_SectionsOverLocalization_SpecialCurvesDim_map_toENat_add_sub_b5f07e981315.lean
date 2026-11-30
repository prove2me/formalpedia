-- Prove2me | Theorems.hex_27.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:20.719833+00:00
-- url     : https://prove2.me/theorems/2797dc49-bd21-5599-8f5f-6ca0bca19a6d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim map to ENat add sub b5f07e981315: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Speci
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim map to ENat add sub b5f07e981315 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Special Curves Dim map to ENat add sub b5f07e981315 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L309-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean#L309-L318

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315 (n : Cardinal) (m : ℕ) :
    WithBot.map (fun d : ℕ∞ => WithTop.map (fun e : ℕ => (e : ℤ) - m) d) (((n + m).toENat : ℕ∞) : WithBot ℕ∞) =
      WithBot.map (fun d : ℕ∞ => WithTop.map (fun e : ℕ => (e : ℤ)) d) ((n.toENat : ℕ∞) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SpecialCurvesDim».«map_toENat_add_sub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SpecialCurvesDim_map_toENat_add_sub_b5f07e981315
