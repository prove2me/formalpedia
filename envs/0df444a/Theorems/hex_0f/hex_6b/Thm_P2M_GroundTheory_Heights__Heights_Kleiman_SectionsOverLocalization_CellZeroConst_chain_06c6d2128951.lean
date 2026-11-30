-- Prove2me | Theorems.hex_0f.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_chain_06c6d2128951
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_chain_06c6d2128951
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:31:42.914133+00:00
-- url     : https://prove2.me/theorems/0f6b147a-c05a-5bd9-88e7-ee7c1d092949
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const chain 06c6d2128951: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const chain
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const chain 06c6d2128951 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Zero Const chain 06c6d2128951 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L136-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsPt.lean#L136-L159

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
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_chain_06c6d2128951 (S : Type) [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
    (s : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.Cell K ι 0 → Ω) (hs : cellD S y 0 s = 0) (d d' : ∀ k, ι k)
    (hd : ∀ l, y ⟨l, d l⟩ ≠ 0) (hd' : ∀ l, y ⟨l, d' l⟩ ≠ 0) :
    s (pt d) = s (pt d') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellZeroConst».«chain» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellZeroConst_chain_06c6d2128951
