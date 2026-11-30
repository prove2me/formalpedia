-- Prove2me | Theorems.hex_15.hex_1b.Thm_OAI_SharpPlanar_CachedData_column79_0_contains_g
-- name    : OAI.SharpPlanar.CachedData.column79_0_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T10:29:31.315928+00:00
-- url     : https://prove2.me/theorems/151b115c-167b-4b4b-98d5-ca412649344a
-- title:
--   OAI.SharpPlanar.CachedData.column79_0_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.column79_0_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/Columns80.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns80.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma column79_0_contains_g (j : Fin 6) (i k : Fin 16) :
--       (column79_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction false 79 j.val (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.fejerWeight`, `OAI.SharpPlanar.IntegerBasis.basisFunction` and `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.column79_0` (definitions bundle `OAIQ098G211` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.U79.entry0_0_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry1_0_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry3_0_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry4_0_contains_g`, `OAI.SharpPlanar.Numerical.U79.entry5_0_contains_g`, `OAI.SharpPlanar.Numerical.U79.wuminus_column_g` and `OAI.SharpPlanar.Numerical.U79.wuplus_column_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns80.lean (declaration OAI.SharpPlanar.CachedData.column79_0_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_8d.hex_60.Def_OAIQ098G211

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma column79_0_contains_g (j : Fin 6) (i k : Fin 16) :
    (column79_0 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction false 79 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end
