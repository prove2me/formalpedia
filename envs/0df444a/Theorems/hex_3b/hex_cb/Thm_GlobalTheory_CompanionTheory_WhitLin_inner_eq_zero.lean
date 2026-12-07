-- Prove2me | Theorems.hex_3b.hex_cb.Thm_GlobalTheory_CompanionTheory_WhitLin_inner_eq_zero
-- name    : GlobalTheory.CompanionTheory.WhitLin.inner_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:04.439486+00:00
-- url     : https://prove2.me/theorems/3bcb437e-1e4e-591f-8bf1-19971939f311
-- title:
--   Whit Lin: inner eq zero
-- statement:
--   The Whit Lin construction uses the inner eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L61-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L61-L89

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhitLin.inner_eq_zero {Φ : (Fin 2 → F) → ℂ} {ψ : AddChar F Circle} (ν : Measure F)
    [ν.IsAddHaarMeasure] {N : ℤ} (hN : ∀ x, ∀ d ∈ box F N, Φ (x + d) = Φ x) {x₀ : F}
    (hx₀ : ψ x₀ ≠ 1) (h : Fˣ) (hh : (h : F) * x₀ ∈ valBall F N) :
    ∫ x, Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ) ∂ν = 0 := by sorry
