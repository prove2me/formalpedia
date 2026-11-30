-- Prove2me | Theorems.hex_2c.hex_07.Thm_PositivityTheory_ThKEnd_Grp_fd_fin
-- name    : PositivityTheory.ThKEnd.Grp.fd_fin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:26.458108+00:00
-- url     : https://prove2.me/theorems/2c0787db-49a5-5801-be3f-130d317f3ec1
-- title:
--   Grp: fd fin
-- statement:
--   The Grp construction uses the fd fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/UnipotentGroups/KerCocompact.lean#L65-L73

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {Γ : Subgroup G} [Countable Γ]

theorem PositivityTheory.ThKEnd.Grp.fd_fin {C : Set G} (hC : IsCompact C) [T2Space G] (hc : ∀ u, ∃ γ ∈ Γ, γ * u ∈ C) (μ : Measure G) [μ.IsHaarMeasure]
    {𝓕 : Set G} (h : IsFundamentalDomain Γ 𝓕 μ) : μ 𝓕 < ⊤ := by sorry
