-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.taylorExp1_0_9_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:26:21.558088+00:00
-- url     : https://prove2.me/submissions/15c3799a-887c-4f57-b025-aabaa302b277

import Mathlib
import Definitions.hex_4b.hex_ad.Def_OAIQ334E020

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
theorem _root_.solution (j : Fin 31) : ((taylorPhase1_0 j).mul (CI.point 9)).exp = taylorExp1_0_9 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
