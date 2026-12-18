-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_0_0_10_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:27:39.411178+00:00
-- url     : https://prove2.me/submissions/3f68e5fa-083d-4310-818b-d960d988c849

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 0 0 10 r = tr0_0_0_10 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
