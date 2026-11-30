-- Prove2me | Theorems.hex_13.hex_a6.Thm_OAI_SharpPlanar_Numerical_defectminus_lt_one_g
-- name    : OAI.SharpPlanar.Numerical.defectminus_lt_one_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T08:59:37.305478+00:00
-- url     : https://prove2.me/theorems/13a65be7-3988-46dd-9c69-484a72c93672
-- title:
--   OAI.SharpPlanar.Numerical.defectminus_lt_one_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.Numerical.defectminus_lt_one` of [lean/OAI/Analysis/PlanarPacking/FiniteInverse.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteInverse.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.Numerical`):
--
--   ```lean
--   lemma defectminus_lt_one_g : ‖1-(matrixL1 Wminus)*(matrixL1 Aminus)‖ < 1
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.L1Finite`, `OAI.SharpPlanar.matrixL1`, `OAI.SharpPlanar.Numerical.Aminus` and `OAI.SharpPlanar.Numerical.Wminus` (definitions bundle `OAIQ098G004` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.finiteA_bijective_g`, `OAI.SharpPlanar.Numerical.interpolation_exists_unique_g`, `OAI.SharpPlanar.error_large_cap_g`, `OAI.SharpPlanar.error_one_cap_g`, `OAI.SharpPlanar.error_two_cap_g`, `OAI.SharpPlanar.error_zero_cap_g`, `OAI.SharpPlanar.exact_head_lower_g` and `OAI.SharpPlanar.tail_second_bound_g` and the definitions bundle `OAIQ098G362` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteInverse.lean (declaration OAI.SharpPlanar.Numerical.defectminus_lt_one)

import Mathlib
import Definitions.hex_35.hex_f7.Def_OAIQ098G004

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.Numerical
lemma defectminus_lt_one_g : ‖1-(matrixL1 Wminus)*(matrixL1 Aminus)‖ < 1 := by
  sorry
end SharpPlanar.Numerical

end OAI
end
