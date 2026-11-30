-- Prove2me | Theorems.hex_03.hex_0e.Thm_OAI_SharpPlanar_halfSign_0_N1_right_g
-- name    : OAI.SharpPlanar.halfSign_0_N1_right_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T08:57:53.491502+00:00
-- url     : https://prove2.me/theorems/030e0598-0757-4483-91a2-1c6a2410e868
-- title:
--   OAI.SharpPlanar.halfSign_0_N1_right_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.halfSign_0_N1_right` of [lean/OAI/Analysis/PlanarPacking/HalfSign0.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/HalfSign0.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`):
--
--   ```lean
--   lemma halfSign_0_N1_right_g {s : ℝ} (hs : s ∈ Set.Icc 0 (1/2)) :
--       0 ≤ (if true then (1:ℝ) else -1)*exactJet true 0 s
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.exactJet` (definitions bundle `OAIQ098G1651` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.normalizedCandidate_fourier_nonneg_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/HalfSign0.lean (declaration OAI.SharpPlanar.halfSign_0_N1_right)

import Mathlib
import Definitions.hex_96.hex_f3.Def_OAIQ098G1651

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar
lemma halfSign_0_N1_right_g {s : ℝ} (hs : s ∈ Set.Icc 0 (1/2)) :
    0 ≤ (if true then (1:ℝ) else -1)*exactJet true 0 s := by
  sorry
end SharpPlanar

end OAI
end
