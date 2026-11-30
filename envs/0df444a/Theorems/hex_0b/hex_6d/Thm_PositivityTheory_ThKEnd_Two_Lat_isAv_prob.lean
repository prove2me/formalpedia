-- Prove2me | Theorems.hex_0b.hex_6d.Thm_PositivityTheory_ThKEnd_Two_Lat_isAv_prob
-- name    : PositivityTheory.ThKEnd.Two.Lat.isAv_prob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:27:34.052059+00:00
-- url     : https://prove2.me/theorems/0b6d0795-6515-5f2b-9af1-3e20200edd8b
-- title:
--   Lat: is Av prob
-- statement:
--   The Lat construction uses the is Av prob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L101-L105

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}

theorem PositivityTheory.ThKEnd.Two.Lat.isAv_prob (L : Lat Γ) : ∃ lam : Measure G, IsProbabilityMeasure lam ∧
    ∀ (ι : G → H) (f c : H → ℂ), IsAv Γ ι f c → ∀ h, c h = ∫ u, f (ι u * h) ∂lam := by sorry
