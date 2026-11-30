-- Prove2me | Theorems.hex_39.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_FrameAt_colO
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.colO
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:13:32.199799+00:00
-- url     : https://prove2.me/theorems/398d5a95-5ff7-451e-9924-524b68556238
-- title:
--   Frame At: col O
-- statement:
--   The Frame At construction uses the col O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L675-L733
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameMinorValuation.lean#L675-L733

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
  {A : ∀ s, Matrix (Fin (n s)) (Fin (rk Ψ p q s)) Ω}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)] {x₀ : (Σ k, J₀ k) → Ω} {m : Ψ ⊕ Ψ → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.FMX.FrameAt.colO {R : Subring Ω} {F : FrameD n J₀ Ω p q} (hF : FrameIds A x₀ m F) (hR : BaseGood A x₀ R F) (τ : Ψ)
    (hq : 0 < q) : ColFac R (A (.inr τ) * (F.T τ).submatrix (posOf p q (.inr τ)) (posOf p q (.inr τ)))
      (chartX x₀ F ^ m (.inr τ)) := by sorry
