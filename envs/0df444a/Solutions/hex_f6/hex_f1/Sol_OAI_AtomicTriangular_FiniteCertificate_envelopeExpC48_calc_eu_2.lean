-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC48_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:30:17.203485+00:00
-- url     : https://prove2.me/submissions/2329112c-5f29-45b8-88b5-edd2a41445f2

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
open Construction AtomicTriangular.Interval Complex
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 48))).exp.re=envelopeExpC48 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
