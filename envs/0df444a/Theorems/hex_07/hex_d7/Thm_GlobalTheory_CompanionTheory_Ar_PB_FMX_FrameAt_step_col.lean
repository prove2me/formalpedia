-- Prove2me | Theorems.hex_07.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_step_col
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:29:17.22545+00:00
-- url     : https://prove2.me/theorems/07d7aa96-e6fc-4047-916b-f4f4a6bef6dc
-- title:
--   Frame At: step col
-- statement:
--   The Frame At construction uses the step col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L439-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L439-L508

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.step_col (R : Subring Ω) (F : FrameD n J₀ Ω p q) (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F)
    (r : Ψ × Fin (p + q)) (s : Ψ ⊕ Ψ) (i₀ : Fin (rk Ψ p q s)) (hi : (i₀ : ℕ) = 0) (hst : stepOf Ψ p q r = ⟨s, i₀⟩)
    (hpr : IsProperStep (p + q) p r.2) :
    ColFac R (detFac p r.2 (F.T r.1) • (A s * (F.T r.1).submatrix (posOf p q s) (posOf p q s)))
      (∏ k', xb A x₀ ⟨k', F.c k'⟩ ^ bF m r k') := by sorry
