-- Prove2me | Theorems.hex_32.hex_57.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_coker
-- name    : GlobalTheory.GenericFreeness.exists_hasBasisAway_coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:41.978522+00:00
-- url     : https://prove2.me/theorems/3257c2ca-b26b-4936-923f-55b5f17bc5bd
-- title:
--   Generic Freeness: exists has Basis Away coker
-- statement:
--   The Generic Freeness construction uses the exists has Basis Away coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L455-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L455-L470

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe v
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R}

theorem GlobalTheory.GenericFreeness.exists_hasBasisAway_coker {A₀ : Type*} [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A₀ →ₐ[R] A) :
    ∃ a : R, a ≠ 0 ∧
      HasBasisAway a (⊥ : Submodule R (A ⧸ LinearMap.range φ.toLinearMap)) ⊤ := by sorry
