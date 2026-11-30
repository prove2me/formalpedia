-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_17_calc_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T05:25:25.472514+00:00
-- url     : https://prove2.me/submissions/8f88fd59-270d-46d6-abcf-639d77624cad

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

section
-- module Solutions.OAIQ250_TR.Triangular_Taylor_TaylorRows06
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_6_0_17_calc_x_oai (r : Fin 8) : taylorRowBox 0 6 0 17 r = tr0_6_0_17 r := by
  revert r
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_17_calc_x_oai := @OAI.AtomicTriangular.FiniteCertificate.tr0_6_0_17_calc_x_oai
