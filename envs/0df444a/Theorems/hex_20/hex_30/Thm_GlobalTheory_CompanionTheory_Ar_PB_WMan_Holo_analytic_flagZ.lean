-- Prove2me | Theorems.hex_20.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Holo_analytic_flagZ
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo.analytic_flagZ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:05:06.375256+00:00
-- url     : https://prove2.me/theorems/20306b10-1f58-5fa9-bd06-ca1301f805ce
-- title:
--   Holo: analytic flag Z
-- statement:
--   The Holo construction uses the analytic flag Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFirst.lean#L107-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartFirst.lean#L107-L131

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_a8.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFirst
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {n e : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Holo.analytic_flagZ (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) {s : Set (Fin e → ℂ)}
    (zb : (Fin e → ℂ) → (Σ k, baseIdx ι M.blk k) → ℂ) (H : (Fin e → ℂ) → Ψ → Matrix (Fin N) (Fin N) ℂ)
    (hzb : ∀ q, AnalyticOnNhd ℂ (fun w => zb w q) s)
    (hval : ∀ q I, AnalyticOnNhd ℂ (fun w => valAt M.x (F.u q I) (zb w)) s)
    (hH : ∀ τ' a b, AnalyticOnNhd ℂ (fun w => H w τ' a b) s) (q : Σ k, ι k) :
    AnalyticOnNhd ℂ (fun w => flagZ M F (zb w) (H w) q) s := by sorry
