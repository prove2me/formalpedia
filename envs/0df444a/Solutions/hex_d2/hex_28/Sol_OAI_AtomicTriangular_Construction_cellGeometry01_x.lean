-- Prove2me | solution 1 for OAI.AtomicTriangular.Construction.cellGeometry01_x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-12T04:13:22.918056+00:00
-- url     : https://prove2.me/submissions/496d0685-69b1-43e3-8e5d-efb32e22250d

import Mathlib
import Definitions.hex_5e.hex_2d.Def_OAIQ257X011

section
-- module Solutions.OAIQ250_TR.Triangular_Signs_SineGrid0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Construction
lemma cellGeometry01_x_oai (k : Fin 100) :
    0 ≤ cellMagnitude 1 k ∧ cellMagnitude 1 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 1 → 0 ≤ cellSeparation 1 k j ∧ cellSeparation 1 k j≤18) := by
  exact (show ∀ k : Fin 100,
    0 ≤ cellMagnitude 1 k ∧ cellMagnitude 1 k≤3 ∧
    (∀ j : Fin 15,j≠localPivot 1 → 0 ≤ cellSeparation 1 k j ∧ cellSeparation 1 k j≤18) by decide +kernel) k
end AtomicTriangular.Construction
end

end OAI
end

theorem solution : type_of% @OAI.AtomicTriangular.Construction.cellGeometry01_x_oai := @OAI.AtomicTriangular.Construction.cellGeometry01_x_oai
