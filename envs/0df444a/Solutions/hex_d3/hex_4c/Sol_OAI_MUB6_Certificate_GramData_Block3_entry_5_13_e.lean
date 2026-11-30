-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_5_13_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-07T20:41:04.953831+00:00
-- url     : https://prove2.me/submissions/f81f4409-23ba-403c-ba87-0029d226c93f

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check6
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_5_13_e_oai : Z 5 13 =
    ∑ k : Fin 27, lowerUnit entries k 5 * D k * lowerUnit entries k 13 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_5_13_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_5_13_e_oai
