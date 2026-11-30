-- Prove2me | Theorems.hex_28.hex_ca.Thm_OAI_SharpPlanar_CachedData_kernel9_0_contains_g
-- name    : OAI.SharpPlanar.CachedData.kernel9_0_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T17:51:07.726647+00:00
-- url     : https://prove2.me/theorems/28ca5152-3b8f-4f0d-9b37-52df4ff31fce
-- title:
--   OAI.SharpPlanar.CachedData.kernel9_0_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.kernel9_0_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma kernel9_0_contains_g (j : Fin 6) (i k : Fin 16) :
--       (kernel9_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
--         Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(9:ℕ))*
--         (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.lambda` and `OAI.SharpPlanar.z` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.kernel9_0` (definitions bundle `OAIQ098G123` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein9.N0_left.t8_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t13_contains_g`, `OAI.SharpPlanar.Bernstein9.N0_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_left.t12_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_left.t13_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_left.t2_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_left.t8_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_right.t12_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_right.t13_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_right.t2_contains_g`, `OAI.SharpPlanar.Bernstein9.N1_right.t8_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_13_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_3_contains_g`, `OAI.SharpPlanar.CachedData.hk9_1_8_contains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_6.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_0_1_9.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_11.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_12.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_2.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_6.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_7.realContains_g`, `OAI.SharpPlanar.CachedData.hm9_1_1_9.realContains_g`, `OAI.SharpPlanar.Numerical.lentry1_0_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_1_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_2_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_4_contains_g`, `OAI.SharpPlanar.Numerical.lentry1_5_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_2_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_3_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_4_contains_g`, `OAI.SharpPlanar.Numerical.lentry7_5_contains_g`, `OAI.SharpPlanar.Residual9.bound0_0_g`, `OAI.SharpPlanar.Residual9.bound0_1_g`, `OAI.SharpPlanar.Residual9.bound1_0_g` and `OAI.SharpPlanar.Residual9.bound1_1_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues10.lean (declaration OAI.SharpPlanar.CachedData.kernel9_0_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_bc.hex_f8.Def_OAIQ098G123

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel9_0_contains_g (j : Fin 6) (i k : Fin 16) :
    (kernel9_0 j i k).Contains (lambda (quadraturePoint j.val (16*i.val+k.val))*
      Complex.exp (Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val))*(9:ℕ))*
      (if false then Complex.I*Real.pi*z (quadraturePoint j.val (16*i.val+k.val)) else 1)) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
