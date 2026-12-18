-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpB16_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:20:06.385664+00:00
-- url     : https://prove2.me/submissions/f2b5f3e4-596e-4c50-b578-e615f700aa1a

import Mathlib
import Definitions.hex_f0.hex_c9.Def_OAIQ334E000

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
theorem _root_.solution (j : Fin 31) : (CI.ofReal (((envelopePhase01 j).re.neg).neg.mul (RI.point 16))).exp.re=envelopeExpB16 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
