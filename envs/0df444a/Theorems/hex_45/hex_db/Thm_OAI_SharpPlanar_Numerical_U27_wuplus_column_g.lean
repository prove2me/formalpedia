-- Prove2me | Theorems.hex_45.hex_db.Thm_OAI_SharpPlanar_Numerical_U27_wuplus_column_g
-- name    : OAI.SharpPlanar.Numerical.U27.wuplus_column_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T09:22:34.497847+00:00
-- url     : https://prove2.me/theorems/45db3f18-123f-44cd-bada-efb4a81e7a1b
-- title:
--   OAI.SharpPlanar.Numerical.U27.wuplus_column_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Numerical.U27.wuplus_column` of [lean/OAI/Analysis/PlanarPacking/Certificate/WUCert27.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/WUCert27.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.Numerical.U27`, with `open IntegerIntervals IntegerBasis IntegerGrid CachedData`):
--
--   ```lean
--   lemma wuplus_column_g (j : Fin 2) : ∑ i, |((Wplus*umat) i j)| < (25:ℝ)/100
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Numerical.Wplus` (definitions bundle `OAIQ098G005` of this split); `OAI.SharpPlanar.Numerical.U27.umat` (definitions bundle `OAIQ098G375` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.Numerical.signedVU_norm_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/WUCert27.lean (declaration OAI.SharpPlanar.Numerical.U27.wuplus_column)

import Mathlib
import Definitions.hex_aa.hex_f0.Def_OAIQ098G005
import Definitions.hex_a0.hex_ff.Def_OAIQ098G375

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.Numerical.U27
open IntegerIntervals IntegerBasis IntegerGrid CachedData
lemma wuplus_column_g (j : Fin 2) : ∑ i, |((Wplus*umat) i j)| < (25:ℝ)/100 := by
  sorry
end SharpPlanar.Numerical.U27

end OAI
end
