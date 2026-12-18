-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData6_11_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T09:58:21.423299+00:00
-- url     : https://prove2.me/submissions/e2fabee9-6035-4983-8af8-08916f87f4cd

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
theorem _root_.solution (j : Fin 31) : remainderBox 1 1 6 j (taylorNormTable 1 1 j)=remainderData6_11 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
