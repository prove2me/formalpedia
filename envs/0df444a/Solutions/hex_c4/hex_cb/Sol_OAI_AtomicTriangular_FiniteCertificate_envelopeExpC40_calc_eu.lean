-- Prove2me | solution 1 for OAI.AtomicTriangular.FiniteCertificate.envelopeExpC40_calc_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T12:44:29.598825+00:00
-- url     : https://prove2.me/submissions/be8aa1a3-89d0-4e2e-9f38-230524a5195e

import Mathlib
import Definitions.hex_7e.hex_ea.Def_OAIQ334E005

section
-- module Solutions.OAIQ334_EU.Triangular_Envelope_EnvelopePsiC
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval Complex
lemma envelopeExpC40_calc_eu_oai (j : Fin 31) : (CI.ofReal (((envelopePhase10 j).re.neg).neg.mul (RI.point 40))).exp.re=envelopeExpC40 j := by
  revert j
  decide +kernel
end AtomicTriangular.FiniteCertificate
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.FiniteCertificate.envelopeExpC40_calc_eu_oai := @OAI.AtomicTriangular.FiniteCertificate.envelopeExpC40_calc_eu_oai
