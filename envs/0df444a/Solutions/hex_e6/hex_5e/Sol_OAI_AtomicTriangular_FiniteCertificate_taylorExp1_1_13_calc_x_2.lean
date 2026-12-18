-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_13_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:34:19.110756+00:00
-- url     : https://prove2.me/submissions/856e0846-17dd-4e78-b188-095ca536002b

import Mathlib
import Definitions.hex_01.hex_03.Def_OAIQ257X020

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
theorem _root_.solution (j : Fin 31) : ((taylorPhase1_1 j).mul (CI.point 13)).exp = taylorExp1_1_13 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
