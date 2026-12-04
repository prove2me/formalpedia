-- Prove2me | Theorems.hex_35.hex_a4.Thm_PositivityTheory_ThKEnd_Cusp_LocB_count
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.count
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:28.653648+00:00
-- url     : https://prove2.me/theorems/35a4c11f-7cf8-5277-8d59-6fdb13bf6413
-- title:
--   Loc B: count
-- statement:
--   The Loc B construction uses the count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L76-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L76-L94

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}

theorem PositivityTheory.ThKEnd.Cusp.LocB.count (h : IsUnif ϖ) {M : Type} (l : (M → ℂ) →ₗ[ℂ] ℂ) (S S' : Set M) (f : M → k) (s : k → M → M)
    (h1 : ∀ Y ∈ S', Le ϖ 0 (f Y)) (h2 : ∀ ρ, Le ϖ 0 ρ → ∀ Y, s ρ Y ∈ S ↔ Y ∈ S' ∧ Le ϖ 1 (f Y - ρ))
    (h3 : ∀ ρ, Le ϖ 0 ρ → l (fun Y => S.indicator 1 (s ρ Y)) = l (S.indicator 1)) :
    l (S'.indicator 1) = (GlobalTheory.SplitWeil.resCard k : ℂ) * l (S.indicator 1) := by sorry
