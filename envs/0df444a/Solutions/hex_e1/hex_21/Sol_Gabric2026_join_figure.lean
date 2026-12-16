-- Prove2me | solution 1 for Gabric2026.join_figure
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:10:58.190852+00:00
-- url     : https://prove2.me/submissions/89190cd0-61cc-480a-a57e-8458e48c6dbd

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem join_figure_arch : join [0, 0, 1, 1] [0, 1, 0, 1] = [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  decide

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution : join [0, 0, 1, 1] [0, 1, 0, 1] = [0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1] := by
  apply Gabric2026.join_figure_arch <;> assumption
