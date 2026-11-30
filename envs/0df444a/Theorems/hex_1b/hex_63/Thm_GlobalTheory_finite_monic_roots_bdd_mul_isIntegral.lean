-- Prove2me | Theorems.hex_1b.hex_63.Thm_GlobalTheory_finite_monic_roots_bdd_mul_isIntegral
-- name    : GlobalTheory.finite_monic_roots_bdd_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:03:01.873626+00:00
-- url     : https://prove2.me/theorems/1b63aed8-6c21-49ab-b84a-726552356e6c
-- title:
--   Global Theory: finite monic roots bdd mul is Integral
-- statement:
--   The Global Theory construction uses the finite monic roots bdd mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegral.lean#L22-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegral.lean#L22-L69

import Mathlib
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial
open GlobalTheory

theorem GlobalTheory.finite_monic_roots_bdd_mul_isIntegral :
    ∀ (F : Type) [Field F] [NumberField F] (n N : ℕ) (B : ℝ), 0 < N →
    {P : Polynomial F | P.Monic ∧ P.natDegree = n ∧ ∀ φ : F →+* ℂ, ∀ w ∈ (P.map φ).roots,
      ‖w‖ ≤ B ∧ IsIntegral ℤ ((N : ℂ) * w)}.Finite := by sorry
