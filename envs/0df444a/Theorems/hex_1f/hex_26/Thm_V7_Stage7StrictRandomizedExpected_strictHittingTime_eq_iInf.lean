-- Prove2me | Theorems.hex_1f.hex_26.Thm_V7_Stage7StrictRandomizedExpected_strictHittingTime_eq_iInf
-- name    : V7.Stage7StrictRandomizedExpected.strictHittingTime_eq_iInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:35:52.296693+00:00
-- url     : https://prove2.me/theorems/1f26782e-d4ef-5f71-8f6c-229ee0c19d83
-- title:
--   Stage7 Strict Randomized Expected: strict Hitting Time eq i Inf
-- statement:
--   The frozen `sInf` hitting time is the countable infimum of measurable
--   horizon values (finite at successful horizons, top otherwise).
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L136-L152
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage7StrictRandomizedExpected/Expected.lean#L136-L152

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable

theorem V7.Stage7StrictRandomizedExpected.strictHittingTime_eq_iInf (method : StrictLocalMethod)
    (oracle : PairOracle 1) (traces : ℕ → StrictTranscript) :
    strictHittingTime method oracle traces =
      ⨅ N : ℕ, if StrictSuccessThrough method oracle (traces N) N
        then (N : ENNReal) else ⊤ := by sorry
