-- Prove2me | Theorems.hex_01.hex_e7.Thm_OAI_SharpPlanar_CachedData_mpower1_1_eq_g
-- name    : OAI.SharpPlanar.CachedData.mpower1_1_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:08:29.709757+00:00
-- url     : https://prove2.me/theorems/01e7e6a9-8b87-45a9-a809-f8d443ebef69
-- title:
--   OAI.SharpPlanar.CachedData.mpower1_1_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower1_1_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower1_1_eq_g (j : Fin 6) (i k : Fin 16) : mpower1_1Expr j i k = mpower1_1 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.mpower1_1Expr` (definitions bundle `OAIQ098G1465` of this split); `OAI.SharpPlanar.CachedData.mpower1_1` (definitions bundle `OAIQ098G441` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.hm1_1_1_1.contains_g` and `OAI.SharpPlanar.CachedData.mpower1_2_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean (declaration OAI.SharpPlanar.CachedData.mpower1_1_eq)

import Mathlib
import Definitions.hex_05.hex_e2.Def_OAIQ098G441
import Definitions.hex_83.hex_5c.Def_OAIQ098G1465

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower1_1_eq_g (j : Fin 6) (i k : Fin 16) : mpower1_1Expr j i k = mpower1_1 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
