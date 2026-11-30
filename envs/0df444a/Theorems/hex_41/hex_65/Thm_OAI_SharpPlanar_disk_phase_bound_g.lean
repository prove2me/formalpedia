-- Prove2me | Theorems.hex_41.hex_65.Thm_OAI_SharpPlanar_disk_phase_bound_g
-- name    : OAI.SharpPlanar.disk_phase_bound_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-07T23:15:42.713307+00:00
-- url     : https://prove2.me/theorems/41659184-eea7-4d0c-97d2-9a7ab0aab7fc
-- title:
--   OAI.SharpPlanar.disk_phase_bound_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.disk_phase_bound` of [lean/OAI/Analysis/PlanarPacking/Cardinal.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Cardinal.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ComplexConjugate ENNReal`, `open MeasureTheory`, `open MeasureTheory Set`):
--
--   ```lean
--   lemma disk_phase_bound_g {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
--       (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
--       ‖Complex.exp (-Complex.I*Real.pi*t*n)‖ ≤ Real.exp (100*Real.pi/6)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.diskCenter` (definitions bundle `OAIQ098G072` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.complexU_disk_bound_g` and `OAI.SharpPlanar.complexV_disk_bound_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Cardinal.lean (declaration OAI.SharpPlanar.disk_phase_bound)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory

namespace SharpPlanar
open MeasureTheory Set

lemma disk_phase_bound_g {j n : ℕ} (hj : j < 6) (hn : n ≤ 100) {t : ℂ}
    (ht : ‖t-(diskCenter j:ℂ)‖ ≤ 1/6) :
    ‖Complex.exp (-Complex.I*Real.pi*t*n)‖ ≤ Real.exp (100*Real.pi/6) := by
  sorry

end SharpPlanar

end OAI
end
