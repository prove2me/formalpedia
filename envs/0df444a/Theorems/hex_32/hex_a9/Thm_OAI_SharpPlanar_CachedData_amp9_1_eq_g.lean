-- Prove2me | Theorems.hex_32.hex_a9.Thm_OAI_SharpPlanar_CachedData_amp9_1_eq_g
-- name    : OAI.SharpPlanar.CachedData.amp9_1_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T10:25:28.074639+00:00
-- url     : https://prove2.me/theorems/32a957a3-7b87-4b59-8720-51eb53e52bf9
-- title:
--   OAI.SharpPlanar.CachedData.amp9_1_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.amp9_1_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma amp9_1_eq_g (j : Fin 6) (i k : Fin 16) : amp9_1Expr j i k = amp9_1 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.amp9_1` and `OAI.SharpPlanar.CachedData.amp9_1Expr` (definitions bundle `OAIQ098G104` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.CachedData.column93_1_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Amplitudes.lean (declaration OAI.SharpPlanar.CachedData.amp9_1_eq)

import Mathlib
import Definitions.hex_d4.hex_55.Def_OAIQ098G104

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma amp9_1_eq_g (j : Fin 6) (i k : Fin 16) : amp9_1Expr j i k = amp9_1 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
