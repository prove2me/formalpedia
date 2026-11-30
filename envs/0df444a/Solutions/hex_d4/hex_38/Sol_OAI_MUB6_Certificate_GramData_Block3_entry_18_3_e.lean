-- Prove2me | solution 1 for OAI.MUB6.Certificate.GramData.Block3.entry_18_3_e
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-10T09:09:36.567516+00:00
-- url     : https://prove2.me/submissions/0bbd5223-9d68-41a8-b995-a43d21b91b42

import Mathlib
import Definitions.hex_4e.hex_2e.Def_OAIQ106E002
import Definitions.hex_63.hex_50.Def_OAIQ106E147

section
-- module Solutions.OAIQ106_MUB.MutuallyUnbiased_GramData_Block3Check20
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace MUB6.Certificate.GramData.Block3

open Matrix
open scoped BigOperators

theorem entry_18_3_e_oai : Z 18 3 =
    ∑ k : Fin 27, lowerUnit entries k 18 * D k * lowerUnit entries k 3 := by
  decide +kernel

end MUB6.Certificate.GramData.Block3

end OAI
end

theorem solution : type_of% @OAI.MUB6.Certificate.GramData.Block3.entry_18_3_e_oai := @OAI.MUB6.Certificate.GramData.Block3.entry_18_3_e_oai
