-- Prove2me | Theorems.hex_1d.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_core
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:50.467282+00:00
-- url     : https://prove2.me/theorems/1d2c01ea-c713-5798-ae2b-3b44872bd57c
-- title:
--   Gr Chart: core
-- statement:
--   The Gr Chart construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L134-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPermOfRange.lean#L134-L276

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.core (j : ℕ) (A S I₀ : Finset (Fin N)) (hS : S ⊆ A) (hI : I₀ ⊆ A) (hc : I₀.card = S.card)
    (hin : ∀ a ∈ A, ∀ b ∈ A, ((a : ℕ) < N - j ↔ (b : ℕ) < N - j))
    (hout : ∀ a ∈ A, ∀ b, b ∉ A → ¬ ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)) :
    ∃ (C : Matrix (Fin N) (Fin N) ℂ) (B : Finset (Fin N) → Matrix (Fin N) (Fin N) ℂ),
      ∀ (h : Matrix (Fin N) (Fin N) ℂ) (a : ℂ) (w : Finset (Fin N) → ℂ), IsBlockDiag j h → a ≠ 0 →
        (∀ I, I.card = S.card → I ⊆ A → w I = a * minorIJ h I S) → w I₀ ≠ 0 →
        IsBlockDiag j (grMat C B I₀ w) ∧ (grMat C B I₀ w).det ≠ 0 ∧
          ∀ I, minorIJ (grMat C B I₀ w) I S * w I₀ = a * minorIJ h I S := by sorry
