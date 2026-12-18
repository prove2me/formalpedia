-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.remainderData4_01_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T08:30:17.336247+00:00
-- url     : https://prove2.me/submissions/d023afde-0c31-4393-a880-35955ef2175b

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
theorem _root_.solution (j : Fin 31) : remainderBox 0 1 4 j (taylorNormTable 0 1 j)=remainderData4_01 j := by
  revert j; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
