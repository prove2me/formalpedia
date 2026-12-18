-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData2_11_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:53:08.838611+00:00
-- url     : https://prove2.me/submissions/719a52f2-e3cf-4322-a521-00571b88be91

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 1 2 j (taylorNormTable 1 1 j)=remainderData2_11 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
