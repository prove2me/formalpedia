-- Prove2me | Theorems.hex_3c.hex_33.Thm_OAI_AtomicTriangular_FiniteCertificate_tr0_0_1_19_calc_x
-- name    : OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_19_calc_x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-12T04:50:32.639521+00:00
-- url     : https://prove2.me/theorems/3c335ae7-482f-4678-a4a3-f90b5b13c223
-- title:
--   OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_19_calc_x: intermediate lemma from OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.AtomicTriangular.sharp_gaussian_minorants_atomic`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An atomic certificate for triangular-lattice universal optimality (result family 090)*, OpenAI Math Release, September 26, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_19_calc` of [lean/OAI/Analysis/Triangular/Taylor/TaylorRows00.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows00.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.AtomicTriangular.FiniteCertificate`, with `open scoped BigOperators`, `open Construction AtomicTriangular.Interval`):
--
--   ```lean
--   lemma tr0_0_1_19_calc_x (r : Fin 8) : taylorRowBox 0 0 1 19 r = tr0_0_1_19 r
--   ```
--
--   **Definitions.** The statement is written with `OAI.AtomicTriangular.Interval.RI` (definitions bundle `OAIQ257X000` of this split); `OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_19` (definitions bundle `OAIQ257X020` of this split); `OAI.AtomicTriangular.FiniteCertificate.taylorRowBox` (definitions bundle `OAIQ257X023` of this split).
--
--   **Used by.** The proof of `OAI.AtomicTriangular.FiniteCertificate.frozenTaylorRowBox_mem_x` of this split imports it.
-- source:
--   OpenAI, An atomic certificate for triangular-lattice universal optimality (result family 090), OpenAI Math Release, September 26, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-atomic-certificate-for-triangular-lattice-universal-optimality-September-26-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/Triangular/Taylor/TaylorRows00.lean (declaration OAI.AtomicTriangular.FiniteCertificate.tr0_0_1_19_calc)

import Mathlib
import Definitions.hex_57.hex_e6.Def_OAIQ257X023

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators
namespace AtomicTriangular.FiniteCertificate
open Construction AtomicTriangular.Interval

lemma tr0_0_1_19_calc_x (r : Fin 8) : taylorRowBox 0 0 1 19 r = tr0_0_1_19 r := by
  sorry
end AtomicTriangular.FiniteCertificate
end

end OAI
end
