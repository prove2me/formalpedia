-- Prove2me | Theorems.hex_0d.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_sum_fbf18d98f707
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_sum_fbf18d98f707
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:46.784298+00:00
-- url     : https://prove2.me/theorems/0d0ab687-5897-55d0-ab3d-ce5855020b78
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif sum fbf18d98f707: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif sum
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif sum fbf18d98f707 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif sum fbf18d98f707 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L599-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L599-L606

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_sum_fbf18d98f707 (g : K → (∀ k, Finset (ι k)) → Ω) (I : ∀ k, Finset (ι k)) :
    dif y (fun J => ∑ k, g k J) I = ∑ k, dif y (g k) I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«dif_sum» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_sum_fbf18d98f707
