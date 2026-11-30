-- Prove2me | Theorems.hex_0b.hex_ec.Thm_OAI_AtomicTriangular_Construction_cell_geometry_eu
-- name    : OAI.AtomicTriangular.Construction.cell_geometry_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T13:11:53.647208+00:00
-- url     : https://prove2.me/theorems/0bec5f61-f2d5-4545-8b63-16ed78ed565a
-- title:
--   OAI.AtomicTriangular.Construction.cell_geometry_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.Construction.cell_geometry` of [lean/OAI/Analysis/Triangular/Signs/SineGridChecks.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/SineGridChecks.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.Construction`, with `open scoped BigOperators`):
--
--   ```lean
--   lemma cell_geometry_eu (u : Fin 30) (k : Fin 100) :
--       0 ≤ cellMagnitude u k ∧ cellMagnitude u k≤3 ∧
--       (∀ j : Fin 15,j≠localPivot u → 0 ≤ cellSeparation u k j ∧ cellSeparation u k j≤18)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.cellMagnitude`, `OAI.AtomicTriangular.Construction.cellSeparation` and `OAI.AtomicTriangular.Construction.localPivot` (definitions bundle `OAIQ334E011` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.Construction.global_signs_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/SineGridChecks.lean (declaration OAI.AtomicTriangular.Construction.cell_geometry)

import Mathlib
import Definitions.hex_37.hex_15.Def_OAIQ334E011

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.Construction
lemma cell_geometry_eu (u : Fin 30) (k : Fin 100) :
    0 ≤ cellMagnitude u k ∧ cellMagnitude u k≤3 ∧
    (∀ j : Fin 15,j≠localPivot u → 0 ≤ cellSeparation u k j ∧ cellSeparation u k j≤18) := by
  sorry
end AtomicTriangular.Construction
end

end OAI
end
