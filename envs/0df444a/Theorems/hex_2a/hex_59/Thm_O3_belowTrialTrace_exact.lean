-- Prove2me | Theorems.hex_2a.hex_59.Thm_O3_belowTrialTrace_exact
-- name    : O3.belowTrialTrace_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:34:31.752834+00:00
-- url     : https://prove2.me/theorems/2a59fbb4-5ace-4941-8043-854476c691ab
-- title:
--   O3: below Trial Trace exact
-- statement:
--   The O3 construction uses the below Trial Trace exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L246-L255
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/BelowTwo.lean#L246-L255

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3

theorem O3.belowTrialTrace_exact {d N : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin N → Vec d) (extraction : Vec d) :
    ObservationTraceExact oracle (belowTrialTrace oracle y accelerated extraction) := by sorry
