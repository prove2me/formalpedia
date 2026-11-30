-- Prove2me | Theorems.hex_21.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_step_facts
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:10:03.798904+00:00
-- url     : https://prove2.me/theorems/2131183c-eabc-4b6a-95c1-91e450776b04
-- title:
--   Frame At: step facts
-- statement:
--   The Frame At construction uses the step facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L391-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L391-L437

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_95.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrix
import Definitions.hex_0a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameMinorValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt
open AlgebraicGeometry CategoryTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  (A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω)
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] (x₀ : (Σ k, J₀ k) → Ω) (m : Ψ ⊕ Ψ → ℕ)
omit [Fintype Ψ]

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_facts (r : Ψ × Fin (p + q)) (s : Ψ ⊕ Ψ) (i₀ : Fin (rk Ψ p q s)) (hi : (i₀ : ℕ) = 0)
    (hst : stepOf Ψ p q r = ⟨s, i₀⟩) :
    stepCols (p + q) p r.2 = {posOf p q s i₀} ∧
      (∀ b, posOf p q s b ∈ if (r.2 : ℕ) + 1 ≤ p then wIdx (p + q) p else omIdx (p + q) p) ∧
      ∀ a b, ((posOf p q s a : ℕ) < p + q - p ↔ (posOf p q s b : ℕ) < p + q - p) := by sorry
