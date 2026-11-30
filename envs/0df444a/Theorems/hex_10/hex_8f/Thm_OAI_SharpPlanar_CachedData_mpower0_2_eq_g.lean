-- Prove2me | Theorems.hex_10.hex_8f.Thm_OAI_SharpPlanar_CachedData_mpower0_2_eq_g
-- name    : OAI.SharpPlanar.CachedData.mpower0_2_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T00:38:58.767119+00:00
-- url     : https://prove2.me/theorems/108f5a17-3b21-4e75-88a4-72f86b1b5166
-- title:
--   OAI.SharpPlanar.CachedData.mpower0_2_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower0_2_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower0_2_eq_g (j : Fin 6) (i k : Fin 16) : mpower0_2Expr j i k = mpower0_2 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.mpower0_2Expr` (definitions bundle `OAIQ098G1468` of this split); `OAI.SharpPlanar.CachedData.mpower0_2` (definitions bundle `OAIQ098G423` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.mpower0_2_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean (declaration OAI.SharpPlanar.CachedData.mpower0_2_eq)

import Mathlib
import Definitions.hex_24.hex_a1.Def_OAIQ098G423
import Definitions.hex_86.hex_3d.Def_OAIQ098G1468

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower0_2_eq_g (j : Fin 6) (i k : Fin 16) : mpower0_2Expr j i k = mpower0_2 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
