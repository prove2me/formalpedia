-- Prove2me | solution 1 for Han2026Stern.sternLike_values
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:15:04.399575+00:00
-- url     : https://prove2.me/submissions/46ec39e4-f200-4ac1-955c-d062f8801edc

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem sternLike_values_arch :
    (List.range 10).map sternLike = [1, 0, -1, -2, -1, 0, -1, 2, 1, 4] := by
  decide

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    (List.range 10).map sternLike = [1, 0, -1, -2, -1, 0, -1, 2, 1, 4] := by
  apply Han2026Stern.sternLike_values_arch <;> assumption
