-- Prove2me | Theorems.hex_03.hex_2e.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorNormTable_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.taylorNormTable_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T20:33:34.170709+00:00
-- url     : https://prove2.me/theorems/032ead55-2307-4719-b95c-bc9f096f37b0
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.taylorNormTable_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.taylorNormTable_mem` of [lean/OAI/Analysis/Triangular/Signs/RemainderNorm.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/RemainderNorm.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma taylorNormTable_mem_eu (q br : Fin 2) (j : Fin 31) : (taylorNormTable q br j).Mem ‖taylorPhase q br (frequency j)‖
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.frequency` and `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.Construction.taylorPhase` (definitions bundle `OAIQ334E009` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorNormTable` (definitions bundle `OAIQ334E019` of this split).
--
--   **Used by.** The proofs of `OAI.AtomicTriangular.FiniteCertificate.remainderColumns1_0_bound_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderColumns2_0_bound_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderConst0_1_bound_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderConst5_0_bound_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderData0_00_mem_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderData0_10_mem_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderData0_11_mem_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderData2_00_mem_eu`, `OAI.AtomicTriangular.FiniteCertificate.remainderTable1_eu` and `OAI.AtomicTriangular.FiniteCertificate.remainderTable2_eu` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Signs/RemainderNorm.lean (declaration OAI.AtomicTriangular.FiniteCertificate.taylorNormTable_mem)

import Mathlib
import Definitions.hex_29.hex_38.Def_OAIQ334E009
import Definitions.hex_5b.hex_6a.Def_OAIQ334E019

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
lemma taylorNormTable_mem_eu (q br : Fin 2) (j : Fin 31) : (taylorNormTable q br j).Mem ‖taylorPhase q br (frequency j)‖ := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
