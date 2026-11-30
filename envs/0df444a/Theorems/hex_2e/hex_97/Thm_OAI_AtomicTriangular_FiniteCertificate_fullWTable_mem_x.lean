-- Prove2me | Theorems.hex_2e.hex_97.Thm_OAI_AtomicTriangular_FiniteCertificate_fullWTable_mem_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.fullWTable_mem_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T03:34:29.556106+00:00
-- url     : https://prove2.me/theorems/2e97b954-9053-4d3d-9a29-c0d07311ff12
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.fullWTable_mem_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.fullWTable_mem` of [lean/OAI/Analysis/Triangular/Envelope/EnvelopeNorms.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopeNorms.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma fullWTable_mem_x (i : Fin 15) (d : Fin 2) : (fullWTable i d).Mem (fullTailW i d)
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.fullTailW`, `OAI.AtomicTriangular.FiniteCertificate.fullWTable` and `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ257X000` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.boundD_mem_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopeNorms.lean (declaration OAI.AtomicTriangular.FiniteCertificate.fullWTable_mem)

import Mathlib
import Definitions.hex_c2.hex_65.Def_OAIQ257X000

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
lemma fullWTable_mem_x (i : Fin 15) (d : Fin 2) : (fullWTable i d).Mem (fullTailW i d) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
