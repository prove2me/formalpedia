-- Prove2me | Theorems.hex_36.hex_3a.Thm_OAI_SharpPlanar_IntegerCompact_weights10_contains_g
-- name    : OAI.SharpPlanar.IntegerCompact.weights10_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:57:32.572994+00:00
-- url     : https://prove2.me/theorems/363a9c81-c99c-458d-9472-ad0eb7b6c46d
-- title:
--   OAI.SharpPlanar.IntegerCompact.weights10_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.IntegerCompact.weights10_contains` of [lean/OAI/Analysis/PlanarPacking/Fejer.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Fejer.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.IntegerCompact`, with `open IntegerIntervals`):
--
--   ```lean
--   lemma weights10_contains_g (j : Fin 16) : (weights10 j).Contains (fejerWeight (160+j.val))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerCompact.weights10` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.fejerWeight` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.RBox.Contains` (definitions bundle `OAIQ098G083` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.IntegerCompact.weightRows_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Fejer.lean (declaration OAI.SharpPlanar.IntegerCompact.weights10_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.IntegerCompact
open IntegerIntervals
lemma weights10_contains_g (j : Fin 16) : (weights10 j).Contains (fejerWeight (160+j.val)) := by
  sorry
end SharpPlanar.IntegerCompact

end OAI
end
