-- Prove2me | Theorems.hex_1f.hex_71.Thm_OAI_SharpPlanar_CachedData_power1_contains_g
-- name    : OAI.SharpPlanar.CachedData.power1_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T21:21:56.336419+00:00
-- url     : https://prove2.me/theorems/1f71f4a7-eb66-4513-ba86-afad768222eb
-- title:
--   OAI.SharpPlanar.CachedData.power1_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.power1_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma power1_contains_g (j : Fin 6) (i k : Fin 16) :
--       (power1 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(1:ℕ)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.CachedData.power1` (definitions bundle `OAIQ098G054` of this split); `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein1.N0_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t13_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t18_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t19_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t20_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t21_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t22_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t23_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t3_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t8_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t9_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t0_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t10_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t11_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t12_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t17_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t18_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t19_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t20_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t21_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t22_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t7_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t8_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t9_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t0_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t10_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t11_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t17_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t18_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t19_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t1_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t20_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t21_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t22_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t7_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t8_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t9_contains_g`, `OAI.SharpPlanar.CachedData.cm1_16_1_1.contains_g`, `OAI.SharpPlanar.CachedData.column1_0_contains_g`, `OAI.SharpPlanar.CachedData.hk1_0_18_contains_g`, `OAI.SharpPlanar.CachedData.hk1_0_29_contains_g`, `OAI.SharpPlanar.CachedData.hk1_0_30_contains_g`, `OAI.SharpPlanar.CachedData.hk1_0_8_contains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_15.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_16.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_17.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_25.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_26.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_27.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_28.contains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_6.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_0_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_15.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_16.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_17.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_25.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_26.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_27.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_28.contains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_5.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_6.realContains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_7.realContains_g`, `OAI.SharpPlanar.CachedData.power3_contains_g`, `OAI.SharpPlanar.CachedData.tableTerm1_contains_g`, `OAI.SharpPlanar.Numerical.dentry0_3_contains_g`, `OAI.SharpPlanar.Numerical.dentry1_3_contains_g`, `OAI.SharpPlanar.Numerical.dentry2_3_contains_g`, `OAI.SharpPlanar.Numerical.dentry3_3_contains_g`, `OAI.SharpPlanar.Numerical.dentry4_3_contains_g`, `OAI.SharpPlanar.Numerical.dentry5_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry0_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry10_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry11_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry2_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry3_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry4_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry5_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry6_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry8_3_contains_g` and `OAI.SharpPlanar.Numerical.lentry9_3_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Powers10.lean (declaration OAI.SharpPlanar.CachedData.power1_contains)

import Mathlib
import Definitions.hex_38.hex_79.Def_OAIQ098G054
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma power1_contains_g (j : Fin 6) (i k : Fin 16) :
    (power1 j i k).Contains (Complex.exp (-Complex.I*Real.pi*quadraturePoint j.val (16*i.val+k.val)*(1:ℕ))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
