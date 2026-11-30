-- Prove2me | Theorems.hex_1b.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:18.368003+00:00
-- url     : https://prove2.me/theorems/1b849153-427c-5f6b-bcc2-c77ba8ce2389
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif cone Op 2f5ad1e9baf6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif cone Op 2f5ad1e9baf6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract dif cone Op 2f5ad1e9baf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L342-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L342-L462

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6 (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {f : (∀ k, Finset (ι k)) → Ω} (hf : Supp y f) (k : K)
    (I : ∀ k, Finset (ι k)) :
    dif y (coneOp y c k f) I + coneOp y c k (dif y f) I = f I - projOp y c {k} f I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«dif_coneOp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_dif_coneOp_2f5ad1e9baf6
