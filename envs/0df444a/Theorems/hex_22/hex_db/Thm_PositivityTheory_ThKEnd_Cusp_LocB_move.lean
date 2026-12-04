-- Prove2me | Theorems.hex_22.hex_db.Thm_PositivityTheory_ThKEnd_Cusp_LocB_move
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:48:20.33151+00:00
-- url     : https://prove2.me/theorems/22db9d49-6abf-5ef3-9050-f9769765f1df
-- title:
--   Loc B: move
-- statement:
--   The Loc B construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L149-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LeSuccIff.lean#L149-L205

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.move (h : IsUnif ϖ) (l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ) (a : Fin n) (i : Fin d) (e e' : Fin n → Fin d → ℤ)
    (x₀ : Fin n) (y₀ : Fin d) (hne : ¬ (a = x₀ ∧ i = y₀)) (he : ∀ x y, e x y = e' x y + if x = x₀ ∧ y = y₀ then 1 else 0)
    (δ : Matrix (Fin n) (Fin d) k → Matrix (Fin n) (Fin d) k) (h0 : ∀ Y, δ Y x₀ y₀ = Y a i) (h1 : ∀ Y, δ Y a i = 0)
    (h2 : ∀ (t : k) Y, δ (Y + t • δ Y) = δ Y)
    (h3 : ∀ Y ∈ Box ϖ e', ∀ x y, Le ϖ (e' x y - (e' x₀ y₀ - e' a i)) (δ Y x y))
    (h4 : ∀ t : k, Le ϖ (e' x₀ y₀ - e' a i) t →
      l (fun Y => (Piv ϖ a i e).indicator 1 (Y + t • δ Y)) = l ((Piv ϖ a i e).indicator 1)) :
    l ((Piv ϖ a i e').indicator 1) = (GlobalTheory.SplitWeil.resCard k : ℂ) * l ((Piv ϖ a i e).indicator 1) := by sorry
