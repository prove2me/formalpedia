-- Prove2me | Theorems.hex_04.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:38.39562+00:00
-- url     : https://prove2.me/theorems/048515d7-79bf-4446-8a3b-b87bfed48019
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op sub f29891664221: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op sub f29891664221 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract proj Op sub f29891664221 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L579-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L579-L583

import Mathlib
import Definitions.hex_80.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellPosExact
import Definitions.hex_b1.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SetCApplyNotMem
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
noncomputable section
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellContract
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω]
variable {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k}
omit [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221 (T : Finset K) (a b : (∀ k, Finset (ι k)) → Ω) (I : ∀ k, Finset (ι k)) :
    projOp y c T (fun J => a J - b J) I = projOp y c T a I - projOp y c T b I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«projOp_sub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_projOp_sub_f29891664221
