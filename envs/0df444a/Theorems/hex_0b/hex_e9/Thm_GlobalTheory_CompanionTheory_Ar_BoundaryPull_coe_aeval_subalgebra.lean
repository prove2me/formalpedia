-- Prove2me | Theorems.hex_0b.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_BoundaryPull_coe_aeval_subalgebra
-- name    : GlobalTheory.CompanionTheory.Ar.BoundaryPull.coe_aeval_subalgebra
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:12.554622+00:00
-- url     : https://prove2.me/theorems/0be9d3c9-dbe6-4b23-a2cd-e2fe2a09df39
-- title:
--   Boundary Pull: coe aeval subalgebra
-- statement:
--   The Boundary Pull construction uses the coe aeval subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationKaehlerPrimeIdeal.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationKaehlerPrimeIdeal.lean#L7-L13

import Mathlib
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationKaehlerPrimeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BoundaryPull
open MvPolynomial

theorem GlobalTheory.CompanionTheory.Ar.BoundaryPull.coe_aeval_subalgebra {K : Type} [Field K] [CharZero K] {τ : Type}
    (S : Subalgebra ℚ K) (r : τ → K) (h : ∀ p, r p ∈ S) (g : MvPolynomial τ ℤ) :
    ((aeval (fun p => (⟨r p, h p⟩ : S)) g : S) : K) = aeval r g := by sorry
