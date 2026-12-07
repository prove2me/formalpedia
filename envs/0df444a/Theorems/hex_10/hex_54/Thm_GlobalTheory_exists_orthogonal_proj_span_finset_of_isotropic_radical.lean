-- Prove2me | Theorems.hex_10.hex_54.Thm_GlobalTheory_exists_orthogonal_proj_span_finset_of_isotropic_radical
-- name    : GlobalTheory.exists_orthogonal_proj_span_finset_of_isotropic_radical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:19.344657+00:00
-- url     : https://prove2.me/theorems/1054808d-afe6-50bf-8a27-f26e41fbb4e1
-- title:
--   Global Theory: exists orthogonal proj span finset of isotropic radical
-- statement:
--   The Global Theory construction uses the exists orthogonal proj span finset of isotropic radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormOrthogonalDecomposition.lean#L7-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormOrthogonalDecomposition.lean#L7-L68

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormOrthogonalDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory

theorem GlobalTheory.exists_orthogonal_proj_span_finset_of_isotropic_radical
    {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ) (D : Submodule ℂ V)
    (hadd : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z)
    (hsmul : ∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y)
    (hherm : ∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y))
    (hrad : ∀ x ∈ D, B x x = 0 → ∀ y ∈ D, B y x = 0)
    (t : Finset V) (ht : (↑t : Set V) ⊆ (D : Set V)) :
    ∀ u ∈ D, ∃ a ∈ Submodule.span ℂ (t : Set V),
      ∀ w ∈ Submodule.span ℂ (t : Set V), B w (u - a) = 0 := by sorry
