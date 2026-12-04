-- Prove2me | Theorems.hex_2c.hex_28.Thm_PositivityTheory_ThKEnd_Cusp_LocB_exists_reps
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.exists_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:37.034907+00:00
-- url     : https://prove2.me/theorems/2c283f73-cdcd-5747-b4ae-efe646b3374a
-- title:
--   Loc B: exists reps
-- statement:
--   The Loc B construction uses the exists reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L55-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L55-L74

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.exists_reps (h : IsUnif ϖ) : ∃ R : Finset k, R.card = GlobalTheory.SplitWeil.resCard k ∧ (∀ ρ ∈ R, Le ϖ 0 ρ) ∧
    ∀ x, Le ϖ 0 x → ∃ ρ ∈ R, Le ϖ 1 (x - ρ) ∧ ∀ ρ' ∈ R, Le ϖ 1 (x - ρ') → ρ' = ρ := by sorry
