-- Prove2me | Theorems.hex_02.hex_6a.Thm_OAI_SharpPlanar_CachedData_cm12_1_0_0_s3_eq_g
-- name    : OAI.SharpPlanar.CachedData.cm12_1_0_0.s3_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T02:00:59.831606+00:00
-- url     : https://prove2.me/theorems/026a16c8-c0d6-498a-90a7-e39dd0fa4fe9
-- title:
--   OAI.SharpPlanar.CachedData.cm12_1_0_0.s3_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.cm12_1_0_0.s3_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/UMoments12.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments12.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.cm12_1_0_0`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma s3_eq_g (i : Fin 16) : chunk 3 i = s3 i
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.cm12_1_0_0.s3` (definitions bundle `OAIQ098G108` of this split); `OAI.SharpPlanar.CachedData.cm12_1_0_0.chunk` (definitions bundle `OAIQ098G109` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.U12.entry0_0_contains_g` and `OAI.SharpPlanar.Numerical.U12.entry3_0_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments12.lean (declaration OAI.SharpPlanar.CachedData.cm12_1_0_0.s3_eq)

import Mathlib
import Definitions.hex_a3.hex_24.Def_OAIQ098G109

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace cm12_1_0_0
lemma s3_eq_g (i : Fin 16) : chunk 3 i = s3 i := by
  sorry
end cm12_1_0_0
end SharpPlanar.CachedData

end OAI
end
