-- Prove2me | Theorems.hex_25.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Move_norm_move
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.norm_move
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:39.138611+00:00
-- url     : https://prove2.me/theorems/251f3bf1-590f-50ff-88ec-400aac048564
-- title:
--   Move: norm move
-- statement:
--   The Move construction uses the norm move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L447-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentFrameComparison.lean#L447-L492

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_17.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacChange
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_46.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentFrameComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Move.norm_move {M : FlagModel y Ψ N j} (τ : Ψ) (a b : Fin N) (hb : (b : ℕ) = a + 1)
    (hc : (b : ℕ) < j ∨ j ≤ (a : ℕ)) {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk} {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hz : zb ∈ mcPts (mCoordIdeal M.x)) (hG₂ : M.GoodAt F₂ (mCoordIdeal zb)) {ζ : NonPluckerBlocks M.blk → ℂ}
    (hζ : ∀ k, ζ k ≠ 0) {S h : Matrix (Fin N) (Fin N) ℂ} (hS : IsBlockDiag j S) (hSd : S.det ≠ 0)
    (hh : IsBlockDiag j h) (hd : h.det ≠ 0) {t : ℂ} (ht : t ≠ 0) {z₀ z₁ : (Σ k, ι k) → ℂ}
    (hb₀ : basePart M.blk z₀ = zb) (hn₀ : ∀ k, ∃ i, z₀ ⟨k, i⟩ ≠ 0) (hn₁ : ∀ k, ∃ i, z₁ ⟨k, i⟩ ≠ 0)
    (hs : ∀ i : Fin N, M.blk (τ, i) = none → valAt M.x (F₂.υ (τ, i)) zb * (∏ k', ζ k' ^ M.b (τ, i) k') =
      detFac j i S * valAt M.x (F₁.υ (τ, i)) zb) :
    normRhs M τ a F₁ (fun q => cc M τ ζ S q.1 * z₀ q) (fun q => cc M τ ζ S q.1 * z₁ q) (S * h) t =
      normRhs M τ a F₂ z₀ z₁ h t := by sorry
