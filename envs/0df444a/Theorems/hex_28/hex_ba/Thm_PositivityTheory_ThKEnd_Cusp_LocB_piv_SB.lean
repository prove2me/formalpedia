-- Prove2me | Theorems.hex_28.hex_ba.Thm_PositivityTheory_ThKEnd_Cusp_LocB_piv_SB
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.piv_SB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:46:56.087034+00:00
-- url     : https://prove2.me/theorems/28ba5965-1ca8-5208-86b6-8cb404963fdc
-- title:
--   Loc B: piv SB
-- statement:
--   The Loc B construction uses the piv SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L144-L147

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.piv_SB (h : IsUnif ϖ) (a : Fin n) (i : Fin d) (e : Fin n → Fin d → ℤ) :
    (Piv ϖ a i e).indicator (1 : Matrix (Fin n) (Fin d) k → ℂ) ∈ SB (Matrix (Fin n) (Fin d) k) := by sorry
