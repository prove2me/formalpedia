-- Prove2me | Theorems.hex_45.hex_00.Thm_OAI_AtomicTriangular_FiniteCertificate_psiD37_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.psiD37_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T11:45:04.795614+00:00
-- url     : https://prove2.me/theorems/45007431-b049-4e91-945a-0bdf3805c63e
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.psiD37_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.psiD37_mem` of [lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiD.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiD.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma psiD37_mem_eu (j : Fin 31) : (psiD37 j).Mem (normJetEnvelope (damping 0) (damping 0) 37 (frequency j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.damping`, `OAI.AtomicTriangular.Construction.frequency`, `OAI.AtomicTriangular.Construction.normJetEnvelope` and `OAI.AtomicTriangular.Interval.RI.Mem` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.FiniteCertificate.psiD37` (definitions bundle `OAIQ334E004` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.psiTableD_mem_eu` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Envelope/EnvelopePsiD.lean (declaration OAI.AtomicTriangular.FiniteCertificate.psiD37_mem)

import Mathlib
import Definitions.hex_f7.hex_2a.Def_OAIQ334E004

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
lemma psiD37_mem_eu (j : Fin 31) : (psiD37 j).Mem (normJetEnvelope (damping 0) (damping 0) 37 (frequency j)) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
