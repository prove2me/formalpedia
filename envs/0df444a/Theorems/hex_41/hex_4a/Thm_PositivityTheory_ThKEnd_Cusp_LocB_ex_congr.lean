-- Prove2me | Theorems.hex_41.hex_4a.Thm_PositivityTheory_ThKEnd_Cusp_LocB_ex_congr
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.ex_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:14.407777+00:00
-- url     : https://prove2.me/theorems/414aab43-712e-55b7-99c3-715d37bc984d
-- title:
--   Loc B: ex congr
-- statement:
--   The Loc B construction uses the ex congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L147-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L147-L154

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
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
  {ξ : kˣ →* ℂˣ} {ψ : AddChar k ℂ} {c : ℤ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ} {i₀ i₁ : Fin d}

theorem PositivityTheory.ThKEnd.Cusp.LocB.ex_congr (a : Fin n) (i : Fin d) (p : ℤ) (T : Finset (Fin n)) {β β' : Fin d → ℤ} (γ : Fin d → ℤ)
    (hb : ∀ y, y ≠ i → β y = β' y) : val ϖ l a i p T β γ = val ϖ l a i p T β' γ := by sorry
