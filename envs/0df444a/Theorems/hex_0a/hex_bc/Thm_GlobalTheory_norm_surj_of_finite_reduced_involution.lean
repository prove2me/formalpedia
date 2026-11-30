-- Prove2me | Theorems.hex_0a.hex_bc.Thm_GlobalTheory_norm_surj_of_finite_reduced_involution
-- name    : GlobalTheory.norm_surj_of_finite_reduced_involution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:47.357312+00:00
-- url     : https://prove2.me/theorems/0abc766d-196e-45d3-b967-c9d6b990d3c4
-- title:
--   Global Theory: norm surj of finite reduced involution
-- statement:
--   The Global Theory construction uses the norm surj of finite reduced involution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinQuadRepresentsUnitOfFiniteReduced.lean#L19-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BinQuadRepresentsUnitOfFiniteReduced.lean#L19-L66

import Mathlib
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldCase
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinQuadRepresentsUnitOfFiniteReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.norm_surj_of_finite_reduced_involution : ∀ (R : Type) [CommRing R] [Finite R]
    [IsReduced R] (τ : R →+* R), (∀ x, τ (τ x) = x) → ∀ θ : R, IsUnit (θ - τ θ) →
    ∀ f : R, IsUnit f → τ f = f → ∃ c : R, τ c * c = f := by sorry
