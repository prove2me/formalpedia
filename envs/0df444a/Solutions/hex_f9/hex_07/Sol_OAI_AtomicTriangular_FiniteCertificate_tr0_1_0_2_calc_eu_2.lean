-- Prove2me | solution 2 for OAI.AtomicTriangular.FiniteCertificate.tr0_1_0_2_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T10:08:18.105249+00:00
-- url     : https://prove2.me/submissions/d54d72d4-d96b-4596-8ae5-b94f7370ea4d

import Mathlib
import Definitions.hex_86.hex_fd.Def_OAIQ334E023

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
open Construction AtomicTriangular.Interval

theorem _root_.solution (r : Fin 8) : taylorRowBox 0 1 0 2 r = tr0_1_0_2 r := by
  revert r; decide
end AtomicTriangular.FiniteCertificate
end

end OAI
end
