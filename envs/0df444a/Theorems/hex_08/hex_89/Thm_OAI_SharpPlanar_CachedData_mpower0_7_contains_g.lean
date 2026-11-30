-- Prove2me | Theorems.hex_08.hex_89.Thm_OAI_SharpPlanar_CachedData_mpower0_7_contains_g
-- name    : OAI.SharpPlanar.CachedData.mpower0_7_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T20:55:33.537553+00:00
-- url     : https://prove2.me/theorems/08899986-9816-4c18-9be6-fd50a1136af1
-- title:
--   OAI.SharpPlanar.CachedData.mpower0_7_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower0_7_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower0_7_contains_g (j : Fin 6) (i k : Fin 16) :
--       (mpower0_7 j i k).Contains (momentPower 7 ((quadraturePoint j.val (16*i.val+k.val))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.momentPower` (definitions bundle `OAIQ098G1643` of this split); `OAI.SharpPlanar.CachedData.mpower0_7` (definitions bundle `OAIQ098G436` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein25.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein25.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein25.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein31.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein33.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein33.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein33.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein33.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein36.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein36.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein36.N1_left.ts_contains_g`, `OAI.SharpPlanar.Bernstein36.N1_right.ts_contains_g`, `OAI.SharpPlanar.Bernstein37.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein37.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein37.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein37.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein39.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein39.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein39.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein39.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein3.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein40.N0_left.bound_g`, `OAI.SharpPlanar.Bernstein40.N0_right.bound_g`, `OAI.SharpPlanar.Bernstein40.N1_left.bound_g`, `OAI.SharpPlanar.Bernstein40.N1_right.bound_g`, `OAI.SharpPlanar.Bernstein4.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein7.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_left.t5_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_right.t5_contains_g`, `OAI.SharpPlanar.CachedData.hk15_0_7_contains_g`, `OAI.SharpPlanar.CachedData.hk16_0_7_contains_g`, `OAI.SharpPlanar.CachedData.hk24_0_7_contains_g`, `OAI.SharpPlanar.CachedData.hm0_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm12_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm19_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm19_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_1_0_7.realContains_g` and `OAI.SharpPlanar.CachedData.mpower0_8_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers10.lean (declaration OAI.SharpPlanar.CachedData.mpower0_7_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_5b.hex_f8.Def_OAIQ098G436
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower0_7_contains_g (j : Fin 6) (i k : Fin 16) :
    (mpower0_7 j i k).Contains (momentPower 7 ((quadraturePoint j.val (16*i.val+k.val)))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
