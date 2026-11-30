-- Prove2me | Theorems.hex_33.hex_54.Thm_OAI_SharpPlanar_CachedData_mpower0_5_eq_g
-- name    : OAI.SharpPlanar.CachedData.mpower0_5_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:07:48.357172+00:00
-- url     : https://prove2.me/theorems/33547309-4524-4930-8f7e-67a52d9fa26b
-- title:
--   OAI.SharpPlanar.CachedData.mpower0_5_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower0_5_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower0_5_eq_g (j : Fin 6) (i k : Fin 16) : mpower0_5Expr j i k = mpower0_5 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.mpower0_5Expr` (definitions bundle `OAIQ098G1470` of this split); `OAI.SharpPlanar.CachedData.mpower0_5` (definitions bundle `OAIQ098G431` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein0.N1_right.t5_contains_g`, `OAI.SharpPlanar.Bernstein12.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein13.N0_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein13.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein19.N1_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein21.N1_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein27.N0_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein27.N1_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein28.N0_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein28.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein31.N0_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein31.N1_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_left.t3_contains_g`, `OAI.SharpPlanar.Bernstein3.N1_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein4.N1_left.t3_contains_g`, `OAI.SharpPlanar.CachedData.hm12_0_0_5.contains_g`, `OAI.SharpPlanar.CachedData.hm12_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm13_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm19_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm21_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm28_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm31_0_0_5.contains_g`, `OAI.SharpPlanar.CachedData.hm31_1_0_5.contains_g`, `OAI.SharpPlanar.CachedData.hm3_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm4_1_0_5.realContains_g` and `OAI.SharpPlanar.CachedData.hm7_0_0_5.realContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers5.lean (declaration OAI.SharpPlanar.CachedData.mpower0_5_eq)

import Mathlib
import Definitions.hex_40.hex_0d.Def_OAIQ098G1470

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower0_5_eq_g (j : Fin 6) (i k : Fin 16) : mpower0_5Expr j i k = mpower0_5 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end
