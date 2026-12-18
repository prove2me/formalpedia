-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC40_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:10.599752+00:00
-- url     : https://prove2.me/submissions/5aa27e9d-fe0e-4b93-81ea-4aac9155699d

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 40))).exp.re=envelopeExpC40 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
