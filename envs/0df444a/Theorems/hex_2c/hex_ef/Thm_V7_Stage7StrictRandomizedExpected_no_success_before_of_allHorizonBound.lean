-- Prove2me | Theorems.hex_2c.hex_ef.Thm_V7_Stage7StrictRandomizedExpected_no_success_before_of_allHorizonBound
-- name    : V7.Stage7StrictRandomizedExpected.no_success_before_of_allHorizonBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:37:15.019318+00:00
-- url     : https://prove2.me/theorems/2cef6dfa-0107-4d45-91dc-69d31b6bec72
-- title:
--   Stage7 Strict Randomized Expected: no success before of all Horizon Bound
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the no success before of all Horizon Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L109-L132
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L109-L132

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.no_success_before_of_allHorizonBound
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint)
    (eps H : ℝ) (heps0 : 0 < eps)
    (heps : ∀ ω, (method ω).eps = eps)
    (hx0 : ∀ ω, (method ω).x0 = x0) (N : ℕ) (ω : Ω)
    (hgood :
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H) :
    ∀ m ≤ N, ¬ StrictSuccessThrough (method ω) (hardOracle eps x0 H)
      (causalTrace method x0 (hardOracle eps x0 H) m ω) m := by sorry
