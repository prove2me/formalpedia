-- Prove2me | Theorems.hex_09.hex_65.Thm_OAI_SharpPlanar_CachedData_density1_r0_14_eq_g
-- name    : OAI.SharpPlanar.CachedData.density1_r0_14_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T18:04:46.189692+00:00
-- url     : https://prove2.me/theorems/0965b09a-7e49-4bab-a51c-252ebf7490bc
-- title:
--   OAI.SharpPlanar.CachedData.density1_r0_14_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.density1_r0_14_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/TableDensity1Panel0.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TableDensity1Panel0.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma density1_r0_14_eq_g : ∀ k : Fin 16, density1Expr 0 14 k = density1_r0_14 k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.density1_r0_14` (definitions bundle `OAIQ098G393` of this split); `OAI.SharpPlanar.CachedData.density1Expr` (definitions bundle `OAIQ098G397` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.density1_r0_eq_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/TableDensity1Panel0.lean (declaration OAI.SharpPlanar.CachedData.density1_r0_14_eq)

import Mathlib
import Definitions.hex_15.hex_98.Def_OAIQ098G393
import Definitions.hex_8e.hex_a6.Def_OAIQ098G397

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma density1_r0_14_eq_g : ∀ k : Fin 16, density1Expr 0 14 k = density1_r0_14 k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
