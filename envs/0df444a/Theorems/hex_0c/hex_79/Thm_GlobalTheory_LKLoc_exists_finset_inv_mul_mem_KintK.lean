-- Prove2me | Theorems.hex_0c.hex_79.Thm_GlobalTheory_LKLoc_exists_finset_inv_mul_mem_KintK
-- name    : GlobalTheory.LKLoc.exists_finset_inv_mul_mem_KintK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:51.773137+00:00
-- url     : https://prove2.me/theorems/0c799fe2-be95-5e06-95e5-f319ff6a044d
-- title:
--   LKLoc: exists finset inv mul mem Kint K
-- statement:
--   The LKLoc construction uses the exists finset inv mul mem Kint K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosets.lean#L37-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedSubgroupFiniteCosets.lean#L37-L94

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_0b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlPiEquivSymmContinuous
import Definitions.hex_11.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedSubgroupFiniteCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Classical
open GlobalTheory GlobalTheory.LKLoc

theorem GlobalTheory.LKLoc.exists_finset_inv_mul_mem_KintK : ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] (PadicAlgCl p)),
    FiniteDimensional ℚ_[p] L →
    ∀ (n : ℕ) (B : Subgroup (GL (Fin n) L)) (c : ℝ),
      (∀ z ∈ B, ∀ i j, ‖((((z : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j : L) : PadicAlgCl p)‖ ≤ c) →
      ∃ T : Finset (GL (Fin n) L), (∀ t ∈ T, t ∈ B) ∧ ∀ z ∈ B, ∃ t ∈ T, t⁻¹ * z ∈ GlobalTheory.LKLoc.KintK p L n := by sorry
