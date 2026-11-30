-- Prove2me | Theorems.hex_31.hex_8c.Thm_GlobalTheory_CompanionTheory_Arith_DedekindDescent_single_ext
-- name    : GlobalTheory.CompanionTheory.Arith.DedekindDescent.single_ext
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:37.905841+00:00
-- url     : https://prove2.me/theorems/318cc4ee-2153-5df4-8fca-f12b6a4bbb68
-- title:
--   Dedekind Descent: single ext
-- statement:
--   The Dedekind Descent construction uses the single ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LinIndepDescent.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LinIndepDescent.lean#L7-L35

import Mathlib
import Definitions.hex_c2.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LinIndepDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Arith GlobalTheory.CompanionTheory.Arith.DedekindDescent

theorem GlobalTheory.CompanionTheory.Arith.DedekindDescent.single_ext (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (σ : F →+* ℂ) {κ : Type} [Fintype κ] (b : κ → ℂ)
    (hb : ∀ c : κ → F, ∑ k, σ (c k) * b k = 0 → c = 0) (x : κ → K)
    (h : ∀ τ : K →+* ℂ, τ.comp (algebraMap F K) = σ → ∑ k, b k * τ (x k) = 0) : x = 0 := by sorry
