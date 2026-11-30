-- Prove2me | Theorems.hex_18.hex_ac.Thm_PositivityTheory_Xgp_W_frame_colsB
-- name    : PositivityTheory.Xgp.W.frame_colsB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:39.579284+00:00
-- url     : https://prove2.me/theorems/18acf297-58b1-5e47-9170-0a9e101fbf0b
-- title:
--   W: frame cols B
-- statement:
--   The W construction uses the frame cols B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L23-L44

import Mathlib
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Definitions.hex_0e.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapSumMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)

theorem PositivityTheory.Xgp.W.frame_colsB {τ : Ψ} {a b ca cb : Fin N} {k₀ : K} (s : Swp N j a b ca cb) (hk : M.blk (τ, a) = some k₀)
    {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {H bb : Matrix (Fin N) (Fin N) Φ} (hH : IsBlockDiag j H)
    (hbb : IsBlockDiag j bb) (hbt : bb.BlockTriangular id)
    (e : (F.T τ).map (algebraMap M.Ω Φ) * H = M.g τ * bb) (m : ι k₀) :
    algebraMap M.Ω Φ (detFac j a (F.T τ)) * ((∏ c ∈ (stepCols N j a).erase ca, bb c c) *
      (bb cb cb * vecB M τ a k₀ ca cb m + bb ca cb * y ⟨k₀, m⟩)) =
      algebraMap M.Ω Φ (∏ k', M.x ⟨k', F.c k'⟩ ^ M.b (τ, a) k') *
        ∑ I, algebraMap M.Ω Φ (F.u ⟨k₀, m⟩ I) * minorIJ H I (colsB N j a ca cb) := by sorry
