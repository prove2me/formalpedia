-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpD39_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:21.438993+00:00
-- url     : https://prove2.me/submissions/b4387cc7-032a-4d84-8527-25ba085a8919

import Mathlib
import Definitions.hex_f7.hex_2a.Def_OAIQ334E004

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
open Construction AtomicTriangular.Interval Complex
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase00 j).re.neg).neg.mul (RI.point 39))).exp.re=envelopeExpD39 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
