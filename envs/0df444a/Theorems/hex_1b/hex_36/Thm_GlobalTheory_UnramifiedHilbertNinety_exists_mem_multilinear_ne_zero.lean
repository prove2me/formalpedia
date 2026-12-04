-- Prove2me | Theorems.hex_1b.hex_36.Thm_GlobalTheory_UnramifiedHilbertNinety_exists_mem_multilinear_ne_zero
-- name    : GlobalTheory.UnramifiedHilbertNinety.exists_mem_multilinear_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:17:24.038969+00:00
-- url     : https://prove2.me/theorems/1b361b51-6979-5e81-a83b-04ee8a58bbf0
-- title:
--   Unramified Hilbert Ninety: exists mem multilinear ne zero
-- statement:
--   The Unramified Hilbert Ninety construction uses the exists mem multilinear ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Hilbert90MatrixCoboundaryCharPFiniteLevel.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/Hilbert90MatrixCoboundaryCharPFiniteLevel.lean#L8-L32

import Mathlib
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_e7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Hilbert90MatrixCoboundaryCharPFiniteLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnramifiedHilbertNinety
open GlobalTheory.UnramifiedCrys

theorem GlobalTheory.UnramifiedHilbertNinety.exists_mem_multilinear_ne_zero {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] [DecidableEq ι] (f : MultilinearMap R (fun _ : ι => V) R) (S : Set V)
    (hS : ∀ l : V →ₗ[R] R, (∀ s ∈ S, l s = 0) → l = 0) (v₀ : ι → V) (h₀ : f v₀ ≠ 0) :
    ∃ v : ι → V, (∀ i, v i ∈ S) ∧ f v ≠ 0 := by sorry
