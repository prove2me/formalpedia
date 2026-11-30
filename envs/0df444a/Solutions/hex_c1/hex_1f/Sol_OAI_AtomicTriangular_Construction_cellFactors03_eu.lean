-- Prove2me | solution 1 for OAI.AtomicTriangular.Construction.cellFactors03_eu
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T13:05:17.451203+00:00
-- url     : https://prove2.me/submissions/a222b9ec-129f-4d69-8076-2780113d0e00

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011

section
-- module Solutions.OAIQ334_EU.Triangular_Signs_SineGrid0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Construction
lemma cellFactors03_eu_oai (k : Fin 100) :
    (∀ j : Fin 15, 0 ≤ cellFactor 3 k j) ∧ cellBarrier 3 < ∏ j : Fin 15,(cellFactor 3 k j)^2 := by
  exact (show ∀ k : Fin 100,
    (∀ j : Fin 15, 0 ≤ cellFactor 3 k j) ∧ cellBarrier 3 < ∏ j : Fin 15,(cellFactor 3 k j)^2 by decide +kernel) k
end AtomicTriangular.Construction
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.Construction.cellFactors03_eu_oai := @OAI.AtomicTriangular.Construction.cellFactors03_eu_oai
