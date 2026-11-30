-- Prove2me | Theorems.hex_02.hex_39.Thm_OAI_AtomicTriangular_FiniteCertificate_curvatureBox_mem_eu
-- name    : OAI.AtomicTriangular.FiniteCertificate.curvatureBox_mem_eu
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T21:02:04.259485+00:00
-- url     : https://prove2.me/theorems/0239559c-710c-4c1d-8ed9-bbd45d0c4738
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.curvatureBox_mem_eu: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.universal_energy_minimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.curvatureBox_mem` of [lean/OAI/Analysis/Triangular/Construction/CurvatureBoxes.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/CurvatureBoxes.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval Complex`):
--
--   ```lean
--   lemma curvatureBox_mem_eu (q br : Fin 2) (i : Fin 5) (j : Fin 31)
--       (hp : (curvatureExpInput q br i j).normSq.hi ≤ scale*1024^2) :
--       (curvatureBox q br i j).Mem (curvatureWave q br (curvaturePoint i) (frequency j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Construction.frequency`, `OAI.AtomicTriangular.Interval.scale`, `OAI.AtomicTriangular.Interval.CI.normSq`, `OAI.AtomicTriangular.Interval.RI.Mem` and `OAI.AtomicTriangular.Interval.RI` (definitions bundle `OAIQ334E000` of this split); `OAI.AtomicTriangular.Construction.curvaturePoint` and `OAI.AtomicTriangular.Construction.curvatureWave` (definitions bundle `OAIQ334E011` of this split); `OAI.AtomicTriangular.FiniteCertificate.curvatureExpInput` (definitions bundle `OAIQ334E020` of this split); `OAI.AtomicTriangular.FiniteCertificate.curvatureBox` (definitions bundle `OAIQ334E021` of this split).
--
--   **Used by.** The proofs of `OAI.AtomicTriangular.Construction.tailCurvatureCap_sum_eu` and `OAI.AtomicTriangular.FiniteCertificate.curvatureData01_1_mem_eu` of this split import it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Construction/CurvatureBoxes.lean (declaration OAI.AtomicTriangular.FiniteCertificate.curvatureBox_mem)

import Mathlib
import Definitions.hex_66.hex_bb.Def_OAIQ334E021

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
lemma curvatureBox_mem_eu (q br : Fin 2) (i : Fin 5) (j : Fin 31)
    (hp : (curvatureExpInput q br i j).normSq.hi ≤ scale*1024^2) :
    (curvatureBox q br i j).Mem (curvatureWave q br (curvaturePoint i) (frequency j)) := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
