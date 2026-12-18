-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.periodExpC_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:05.993858+00:00
-- url     : https://prove2.me/submissions/3485af82-1d43-4337-9960-62a38608298a

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal ((envelopePhase10 j).re.mul (RI.point 36))).exp.re=periodExpC j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
