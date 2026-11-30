-- Prove2me | Theorems.hex_33.hex_30.Thm_GlobalTheory_CompanionTheory_PeriodLimitSeq_freq_ker
-- name    : GlobalTheory.CompanionTheory.PeriodLimitSeq.freq_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:35.467352+00:00
-- url     : https://prove2.me/theorems/3330ea44-18af-48cd-a1c2-7a5a967dd16a
-- title:
--   Period Limit Seq: freq ker
-- statement:
--   The Period Limit Seq construction uses the freq ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SiegelLimitImagBound.lean#L42-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SiegelLimitImagBound.lean#L42-L87

import Mathlib
import Definitions.hex_98.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MulVecEqZeroOfPair
import Definitions.hex_81.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SiegelLimitImagBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PeriodLimitSeq
open GlobalTheory.CompanionTheory.PeriodLimit

theorem GlobalTheory.CompanionTheory.PeriodLimitSeq.freq_ker {g : ℕ} (Bs : Matrix (Fin g) (Fin g) ℤ) (σ : Matrix (Fin g) (Fin g) ℂ)
    (σs τs : ℕ → Matrix (Fin g) (Fin g) ℂ) (t : ℕ → ℂ) (us vs : ℕ → Fin g → ℤ) (y : Fin g → ℂ)
    (hσ : Tendsto σs atTop (𝓝 σ)) (ht : Tendsto (fun m => (t m).im) atTop atTop)
    (hτ : ∀ m, τs m = σs m + t m • Bs.map (fun x : ℤ => (x : ℂ)))
    (hy : Tendsto (fun m => (fun k => (us m k : ℂ)) + τs m *ᵥ (fun k => (vs m k : ℂ))) atTop (𝓝 y))
    (v : Fin g → ℤ) (hv : ∃ᶠ m in atTop, vs m = v) :
    Bs *ᵥ v = 0 ∧ ∀ k, (y k).im = ((σ.map Complex.im) *ᵥ (fun k => (v k : ℝ))) k := by sorry
