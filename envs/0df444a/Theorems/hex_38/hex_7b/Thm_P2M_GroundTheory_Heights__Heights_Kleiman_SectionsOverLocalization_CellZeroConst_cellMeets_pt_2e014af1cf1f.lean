-- Prove2me | Theorems.hex_38.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_cellMeets_pt_2e014af1cf1f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_cellMeets_pt_2e014af1cf1f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:32:06.566102+00:00
-- url     : https://prove2.me/theorems/387b58e5-5378-58a8-abed-cab402b6f7cc
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const cell Meets pt 2e014af1cf1f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Cons
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const cell Meets pt 2e014af1cf1f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const cell Meets pt 2e014af1cf1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L25-L27

import Mathlib
import Definitions.hex_4b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerMore
import Definitions.hex_5c.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeetsPt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CellZeroConst
variable {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_cellMeets_pt_2e014af1cf1f {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    CellMeets y (pt c).1 ↔ ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellZeroConst».«cellMeets_pt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_cellMeets_pt_2e014af1cf1f
