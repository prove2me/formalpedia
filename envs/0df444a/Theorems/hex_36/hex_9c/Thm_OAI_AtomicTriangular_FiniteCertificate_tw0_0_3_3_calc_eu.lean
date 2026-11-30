-- Prove2me | Theorems.hex_36.hex_9c.Thm_OAI_AtomicTriangular_FiniteCertificate_tw0_0_3_3_calc_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_3_calc_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T14:04:56.129196+00:00
-- url     : https://prove2.me/theorems/369cbd49-b41d-49e5-985c-37d75dfeae14
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_3_calc_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_3_calc` of [lean/OAI/Analysis/Triangular/Taylor/TaylorWave003.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave003.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma tw0_0_3_3_calc_eu (j : Fin 31) : taylorWaveBox 0 0 3 3 j = tw0_0_3_3 j
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.CI` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_3` (definitions bundle `OAIQ334E018` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorWaveBox` (definitions bundle `OAIQ334E025` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.taylorRowBox_mem_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorWave003.lean (declaration OAI.AtomicTriangular.FiniteCertificate.tw0_0_3_3_calc)

import Mathlib
import Definitions.hex_96.hex_c2.Def_OAIQ334E025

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
lemma tw0_0_3_3_calc_eu (j : Fin 31) : taylorWaveBox 0 0 3 3 j = tw0_0_3_3 j := by
  sorry

end AtomicTriangular.FiniteCertificate
end

end OAI
end
