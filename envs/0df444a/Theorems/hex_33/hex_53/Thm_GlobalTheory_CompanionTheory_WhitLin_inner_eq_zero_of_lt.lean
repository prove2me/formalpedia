-- Prove2me | Theorems.hex_33.hex_53.Thm_GlobalTheory_CompanionTheory_WhitLin_inner_eq_zero_of_lt
-- name    : GlobalTheory.CompanionTheory.WhitLin.inner_eq_zero_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:49.670391+00:00
-- url     : https://prove2.me/theorems/3353fc31-d37b-53c4-9972-3d895f21059e
-- title:
--   Whit Lin: inner eq zero of lt
-- statement:
--   The Whit Lin construction uses the inner eq zero of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L91-L101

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

theorem GlobalTheory.CompanionTheory.WhitLin.inner_eq_zero_of_lt {Φ : (Fin 2 → F) → ℂ} {ψ : AddChar F Circle} (ν : Measure F) {M : ℤ}
    (hM : ∀ x, Φ x ≠ 0 → x ∈ box F M) (h : Fˣ) (hh : ord (h : F) < M) :
    ∫ x, Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ) ∂ν = 0 := by sorry
