-- Prove2me | Theorems.hex_02.hex_73.Thm_OAI_SharpPlanar_CachedData_hk24_0_4_contains_g
-- name    : OAI.SharpPlanar.CachedData.hk24_0_4_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T21:57:54.122459+00:00
-- url     : https://prove2.me/theorems/02739a41-aa02-4171-b621-4d01b6ba0f3b
-- title:
--   OAI.SharpPlanar.CachedData.hk24_0_4_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hk24_0_4_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders24.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders24.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma hk24_0_4_contains_g (j : Fin 6) (i k : Fin 16) :
--       (hk24_0_4 j i k).Contains (fullFactor false 24 4 (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.fullFactor` (definitions bundle `OAIQ098G1680` of this split); `OAI.SharpPlanar.CachedData.hk24_0_4` (definitions bundle `OAIQ098G581` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein24.N0_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_left.t2_contains_g`, `OAI.SharpPlanar.CachedData.hm24_0_0_4.realContains_g` and `OAI.SharpPlanar.CachedData.hm24_1_0_4.realContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders24.lean (declaration OAI.SharpPlanar.CachedData.hk24_0_4_contains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_38.hex_c8.Def_OAIQ098G581
import Definitions.hex_1f.hex_6a.Def_OAIQ098G1680

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma hk24_0_4_contains_g (j : Fin 6) (i k : Fin 16) :
    (hk24_0_4 j i k).Contains (fullFactor false 24 4 (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
