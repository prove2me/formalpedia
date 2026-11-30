-- Prove2me | Theorems.hex_0c.hex_ed.Thm_OAI_SharpPlanar_CachedData_cm25_1_0_1_contains_e
-- name    : OAI.SharpPlanar.CachedData.cm25_1_0_1.contains_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-05T22:06:17.6569+00:00
-- url     : https://prove2.me/theorems/0ced3862-edd9-40a5-9a6a-e1fc833929d0
-- title:
--   OAI.SharpPlanar.CachedData.cm25_1_0_1.contains_e: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.cm25_1_0_1.contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/UMoments25.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments25.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.cm25_1_0_1`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma contains_e : ans.Contains (momentRuleValue quadraturePoint fejerWeight 25 1 false true)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.fejerWeight`, `OAI.SharpPlanar.IntegerBasis.momentRuleValue` and `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098E018` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098E031` of this split); `OAI.SharpPlanar.CachedData.cm25_1_0_1.ans` (definitions bundle `OAIQ098E046` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.U25.entry0_0_contains_e` and `OAI.SharpPlanar.Numerical.U25.entry3_0_contains_e` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/UMoments25.lean (declaration OAI.SharpPlanar.CachedData.cm25_1_0_1.contains)

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031
import Definitions.hex_4b.hex_0e.Def_OAIQ098E046

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace cm25_1_0_1
lemma contains_e : ans.Contains (momentRuleValue quadraturePoint fejerWeight 25 1 false true) := by
  sorry
end cm25_1_0_1
end SharpPlanar.CachedData

end OAI
end
