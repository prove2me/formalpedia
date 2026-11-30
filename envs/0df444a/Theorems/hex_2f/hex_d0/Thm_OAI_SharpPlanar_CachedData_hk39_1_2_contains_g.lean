-- Prove2me | Theorems.hex_2f.hex_d0.Thm_OAI_SharpPlanar_CachedData_hk39_1_2_contains_g
-- name    : OAI.SharpPlanar.CachedData.hk39_1_2_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T23:38:05.471734+00:00
-- url     : https://prove2.me/theorems/2fd039be-15c6-48ce-a0e0-b95f9139af68
-- title:
--   OAI.SharpPlanar.CachedData.hk39_1_2_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hk39_1_2_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders39.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders39.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma hk39_1_2_contains_g (j : Fin 6) (i k : Fin 16) :
--       (hk39_1_2 j i k).Contains (fullFactor true 39 2 (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.fullFactor` (definitions bundle `OAIQ098G1680` of this split); `OAI.SharpPlanar.CachedData.hk39_1_2` (definitions bundle `OAIQ098G658` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein39.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein39.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein39.N1_left.t0_contains_g` and `OAI.SharpPlanar.Bernstein39.N1_right.t0_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders39.lean (declaration OAI.SharpPlanar.CachedData.hk39_1_2_contains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_ed.hex_f4.Def_OAIQ098G658
import Definitions.hex_1f.hex_6a.Def_OAIQ098G1680

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma hk39_1_2_contains_g (j : Fin 6) (i k : Fin 16) :
    (hk39_1_2 j i k).Contains (fullFactor true 39 2 (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
