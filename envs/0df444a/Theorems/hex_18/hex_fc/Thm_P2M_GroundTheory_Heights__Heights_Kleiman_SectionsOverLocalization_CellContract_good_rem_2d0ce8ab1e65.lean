-- Prove2me | Theorems.hex_18.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:02:47.372811+00:00
-- url     : https://prove2.me/theorems/18fc275e-f864-53bd-8385-94d2047259b8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract good rem 2d0ce8ab1e65: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract good re
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract good rem 2d0ce8ab1e65 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cell Contract good rem 2d0ce8ab1e65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L306-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SetCApplyNotMem.lean#L306-L311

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65 {I : ∀ k, Finset (ι k)} (hI : Good y I) {k : K} {i : ι k} (h : ((I k).erase i).Nonempty) :
    Good y (rem I ⟨k, i⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CellContract».«good_rem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CellContract_good_rem_2d0ce8ab1e65
