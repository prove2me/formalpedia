-- Prove2me | Theorems.hex_03.hex_ec.Thm_OAI_SharpPlanar_CachedData_mpower1_2_contains_g
-- name    : OAI.SharpPlanar.CachedData.mpower1_2_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T21:15:18.269402+00:00
-- url     : https://prove2.me/theorems/03ecd39c-5361-4167-bc93-cf038751f222
-- title:
--   OAI.SharpPlanar.CachedData.mpower1_2_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower1_2_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower1_2_contains_g (j : Fin 6) (i k : Fin 16) :
--       (mpower1_2 j i k).Contains (momentPower 2 (z (quadraturePoint j.val (16*i.val+k.val))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.z` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.momentPower` (definitions bundle `OAIQ098G1643` of this split); `OAI.SharpPlanar.CachedData.mpower1_2` (definitions bundle `OAIQ098G455` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein12.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein12.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein19.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein21.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein24.N1_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein40.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein40.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein40.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein40.N1_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t0_contains_g`, `OAI.SharpPlanar.CachedData.hk25_1_3_contains_g`, `OAI.SharpPlanar.CachedData.hk33_1_3_contains_g`, `OAI.SharpPlanar.CachedData.hk37_1_3_contains_g`, `OAI.SharpPlanar.CachedData.hm0_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm31_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm36_0_1_2.contains_g`, `OAI.SharpPlanar.CachedData.hm36_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm36_1_1_2.contains_g`, `OAI.SharpPlanar.CachedData.hm36_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm37_0_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm37_1_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm39_1_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_1_3.realContains_g`, `OAI.SharpPlanar.CachedData.hm7_0_1_3.realContains_g` and `OAI.SharpPlanar.CachedData.mpower1_4_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean (declaration OAI.SharpPlanar.CachedData.mpower1_2_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_8c.hex_e4.Def_OAIQ098G455
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower1_2_contains_g (j : Fin 6) (i k : Fin 16) :
    (mpower1_2 j i k).Contains (momentPower 2 (z (quadraturePoint j.val (16*i.val+k.val)))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
