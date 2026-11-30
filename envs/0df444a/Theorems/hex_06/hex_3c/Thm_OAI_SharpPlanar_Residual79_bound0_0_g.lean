-- Prove2me | Theorems.hex_06.hex_3c.Thm_OAI_SharpPlanar_Residual79_bound0_0_g
-- name    : OAI.SharpPlanar.Residual79.bound0_0_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T02:26:18.219788+00:00
-- url     : https://prove2.me/theorems/063c3f13-647e-4a63-a097-8f4d33ad466e
-- title:
--   OAI.SharpPlanar.Residual79.bound0_0_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Residual79.bound0_0` of [lean/OAI/Analysis/PlanarPacking/Certificate/Residual79.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Residual79.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.Residual79`, with `open Numerical`):
--
--   ```lean
--   lemma bound0_0_g : |tableResidual false (node,false)| < (1:ℝ)/10^9
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Node` (definitions bundle `OAIQ098G000` of this split); `OAI.SharpPlanar.Residual79.node` (definitions bundle `OAIQ098G1646` of this split); `OAI.SharpPlanar.tableResidual` (definitions bundle `OAIQ098G1696` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.residual_finite_exterior_0_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Residual79.lean (declaration OAI.SharpPlanar.Residual79.bound0_0)

import Mathlib
import Definitions.hex_53.hex_df.Def_OAIQ098G1696

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.Residual79
open Numerical
lemma bound0_0_g : |tableResidual false (node,false)| < (1:ℝ)/10^9 := by
  sorry
end SharpPlanar.Residual79

end OAI
end
