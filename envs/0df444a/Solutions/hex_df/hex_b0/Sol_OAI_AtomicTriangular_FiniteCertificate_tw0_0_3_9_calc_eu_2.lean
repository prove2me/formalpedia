-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_9_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:33:10.551448+00:00
-- url     : https://prove2.me/submissions/6e06d911-795e-4809-a4c8-6125afb6092b

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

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
theorem _root_.solution (j : Fin 31) : taylorWaveBox 0 0 3 9 j = tw0_0_3_9 j := by
  revert j; decide

end AtomicTriangular.FiniteCertificate
end

end OAI
end
