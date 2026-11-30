-- Prove2me | Theorems.hex_36.hex_5f.Thm_OAI_AtomicTriangular_FiniteCertificate_jetTable1_15_mem_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.jetTable1_15_mem_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T03:57:24.856571+00:00
-- url     : https://prove2.me/theorems/365f819e-b3be-4132-9a53-0707b0b08b28
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.jetTable1_15_mem_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.jetTable1_15_mem` of [lean/OAI/Analysis/Triangular/Certificate/WaveJetsData.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Certificate/WaveJetsData.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma jetTable1_15_mem_x (j : Fin 31) : (jetTable1_15 j).Mem
--       (jetMultiplier (damping 1) H (finiteNode ⟨7,by norm_num⟩) ⟨1,by norm_num⟩ (frequency j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.damping` and `OAI.AtomicTriangular.Interval.CI.Mem` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.FiniteCertificate.jetTable1_15` (definitions bundle `OAIQ257X008` of this split); `OAI.AtomicTriangular.Construction.H`, `OAI.AtomicTriangular.Construction.finiteNode`, `OAI.AtomicTriangular.Construction.frequency` and `OAI.AtomicTriangular.Construction.jetMultiplier` (the published bundle `Def_AtomicGaussian`).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.jetTable_mem_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Certificate/WaveJetsData.lean (declaration OAI.AtomicTriangular.FiniteCertificate.jetTable1_15_mem)

import Mathlib
import Definitions.hex_ad.hex_0d.Def_AtomicGaussian
import Definitions.hex_9d.hex_22.Def_OAIQ257X008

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
lemma jetTable1_15_mem_x (j : Fin 31) : (jetTable1_15 j).Mem
    (jetMultiplier (damping 1) H (finiteNode ⟨7,by norm_num⟩) ⟨1,by norm_num⟩ (frequency j)) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
