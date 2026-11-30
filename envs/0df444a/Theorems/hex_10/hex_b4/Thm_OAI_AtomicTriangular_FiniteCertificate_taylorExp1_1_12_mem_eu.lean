-- Prove2me | Theorems.hex_10.hex_b4.Thm_OAI_AtomicTriangular_FiniteCertificate_taylorExp1_1_12_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T13:17:32.480209+00:00
-- url     : https://prove2.me/theorems/10b4dd60-66f8-498f-bbba-100ea93a7a99
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_mem` of [lean/OAI/Analysis/Triangular/Taylor/TaylorExp11.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorExp11.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma taylorExp1_1_12_mem_eu (j : Fin 31) : (taylorExp1_1_12 j).Mem (exp (taylorPhase 1 1 (frequency j)*((12:ℤ):ℂ)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.frequency` and `OAI.AtomicTriangular.Interval.CI.Mem` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.Construction.taylorPhase` (definitions bundle `OAIQ334E009` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12` (definitions bundle `OAIQ334E019` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox_mem_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorExp11.lean (declaration OAI.AtomicTriangular.FiniteCertificate.taylorExp1_1_12_mem)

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
lemma taylorExp1_1_12_mem_eu (j : Fin 31) : (taylorExp1_1_12 j).Mem (exp (taylorPhase 1 1 (frequency j)*((12:ℤ):ℂ))) := by
  sorry

end AtomicTriangular.FiniteCertificate
end

end OAI
end
