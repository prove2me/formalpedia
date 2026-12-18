-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData1_01_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:28:21.194439+00:00
-- url     : https://prove2.me/submissions/a86cb77a-a310-4e18-beee-db357e55114d

import Mathlib
import Definitions.hex_52.hex_b0.Def_OAIQ257X021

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
theorem _root_.solution (j : Fin 31) : remainderBox 0 1 1 j (taylorNormTable 0 1 j)=remainderData1_01 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
