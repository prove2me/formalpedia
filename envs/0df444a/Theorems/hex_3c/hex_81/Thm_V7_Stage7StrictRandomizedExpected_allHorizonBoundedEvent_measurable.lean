-- Prove2me | Theorems.hex_3c.hex_81.Thm_V7_Stage7StrictRandomizedExpected_allHorizonBoundedEvent_measurable
-- name    : V7.Stage7StrictRandomizedExpected.allHorizonBoundedEvent_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:36:46.874811+00:00
-- url     : https://prove2.me/theorems/3c81091b-dc4b-4a30-9d18-5abe004ab024
-- title:
--   Stage7 Strict Randomized Expected: all Horizon Bounded Event measurable
-- statement:
--   The Stage7 Strict Randomized Expected construction uses the all Horizon Bounded Event measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L92-L107
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L92-L107

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.allHorizonBoundedEvent_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ)
    (N : ℕ) {H : ℝ} (hH : 0 < H) :
    MeasurableSet {ω |
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H} := by sorry
