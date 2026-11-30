-- Prove2me | Theorems.hex_18.hex_d3.Thm_GlobalTheory_baseChange_polynomial_kills_descent
-- name    : GlobalTheory.baseChange_polynomial_kills_descent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:33.961828+00:00
-- url     : https://prove2.me/theorems/18d35363-698c-4fba-a028-250464024cde
-- title:
--   Global Theory: base Change polynomial kills descent
-- statement:
--   The Global Theory construction uses the base Change polynomial kills descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangePolynomialAnnihilatesDescent.lean#L7-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BaseChangePolynomialAnnihilatesDescent.lean#L7-L70

import Mathlib
import Definitions.hex_35.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangePolynomialAnnihilatesDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.baseChange_polynomial_kills_descent (Ks L0 KB WK ι : Type) [Field Ks] [Field L0] [Field KB]
    [Algebra Ks L0] [Algebra Ks KB] [AddCommGroup WK]
    [Module Ks WK] (rd : L0 →+* KB) (hrd : ∀ a : Ks, rd (algebraMap Ks L0 a) = algebraMap Ks KB a)
    (T0 : Module.End Ks WK) (s : Finset ι) (ρ : ι → Module.End Ks WK) (a : ι → L0) (q : L0[X])
    (hq : ∀ z ∈ LinearMap.range (∑ g ∈ s, a g • LinearMap.baseChange L0 (ρ g)),
      Polynomial.aeval (LinearMap.baseChange L0 T0) q z = 0) :
    ∀ y ∈ LinearMap.range (∑ g ∈ s, rd (a g) • LinearMap.baseChange KB (ρ g)),
      Polynomial.aeval (LinearMap.baseChange KB T0) (q.map rd) y = 0 := by sorry
