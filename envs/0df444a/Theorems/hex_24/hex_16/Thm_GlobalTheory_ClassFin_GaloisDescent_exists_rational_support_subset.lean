-- Prove2me | Theorems.hex_24.hex_16.Thm_GlobalTheory_ClassFin_GaloisDescent_exists_rational_support_subset
-- name    : GlobalTheory.ClassFin.GaloisDescent.exists_rational_support_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:29:08.876273+00:00
-- url     : https://prove2.me/theorems/2416440e-4e19-4cb2-93d0-cd08c7c40526
-- title:
--   Galois Descent: exists rational support subset
-- statement:
--   The Galois Descent construction uses the exists rational support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRational.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GaloisStableSubmoduleLeSpanRational.lean#L68-L74

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_6b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatOfForallComplexRingEquivFixedStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GaloisStableSubmoduleLeSpanRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.GaloisDescent

theorem GlobalTheory.ClassFin.GaloisDescent.exists_rational_support_subset {V κ : Type} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis κ ℂ V) (W : Submodule ℂ V)
    (hW : ∀ σ : ℂ ≃+* ℂ, ∀ w ∈ W, ∃ w' ∈ W, ∀ k, b.repr w' k = σ (b.repr w k)) (n : ℕ) :
    ∀ w ∈ W, w ≠ 0 → (b.repr w).support.card = n →
      ∃ u ∈ W, u ≠ 0 ∧ (∀ k, ∃ q : ℚ, b.repr u k = q) ∧
        (b.repr u).support ⊆ (b.repr w).support := by sorry
