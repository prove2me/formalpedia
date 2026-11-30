-- Prove2me | Theorems.hex_13.hex_0f.Thm_GlobalTheory_finiteField_exists_generator_minpoly
-- name    : GlobalTheory.finiteField_exists_generator_minpoly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:25.522068+00:00
-- url     : https://prove2.me/theorems/130f78d1-936d-4ed2-b4bf-ccb3ec4e77c3
-- title:
--   Global Theory: finite Field exists generator minpoly
-- statement:
--   The Global Theory construction uses the finite Field exists generator minpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFieldExistsGeneratorMinpoly.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFieldExistsGeneratorMinpoly.lean#L6-L22

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpoly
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

theorem GlobalTheory.finiteField_exists_generator_minpoly (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Finite K]
    [Algebra (ZMod l) K] :
    ∃ (a : K) (p : (ZMod l)[X]), p.Monic ∧ Irreducible p ∧ aeval a p = 0 ∧
      aeval a (derivative p) ≠ 0 ∧ (∀ y : K, ∃ q : (ZMod l)[X], aeval a q = y) ∧
      Nat.card K = l ^ p.natDegree := by sorry
