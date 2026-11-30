-- Prove2me | Theorems.hex_13.hex_cc.Thm_OAI_SharpPlanar_finiteEmbedding_apply_g
-- name    : OAI.SharpPlanar.finiteEmbedding_apply_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T03:42:51.771198+00:00
-- url     : https://prove2.me/theorems/13ccc2e7-75a3-4451-8722-68c63562de5b
-- title:
--   OAI.SharpPlanar.finiteEmbedding_apply_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.finiteEmbedding_apply` of [lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar`, with `open scoped BigOperators ENNReal`):
--
--   ```lean
--   lemma finiteEmbedding_apply_g (x : L1Finite ι) (i : Node × Bool) :
--       finiteEmbedding e x i = ∑ j, if e j=i then x j else 0
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.Node` and `OAI.SharpPlanar.residues` (definitions bundle `OAIQ098G000` of this split); `OAI.SharpPlanar.X` (definitions bundle `OAIQ098G001` of this split); `OAI.SharpPlanar.L1Finite` (definitions bundle `OAIQ098G004` of this split); `OAI.SharpPlanar.finiteEmbedding` (definitions bundle `OAIQ098G010` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Numerical.finiteA_bijective_g`, `OAI.SharpPlanar.Numerical.interpolation_exists_unique_g`, `OAI.SharpPlanar.error_large_cap_g`, `OAI.SharpPlanar.error_one_cap_g`, `OAI.SharpPlanar.error_two_cap_g`, `OAI.SharpPlanar.error_zero_cap_g`, `OAI.SharpPlanar.exact_head_lower_g`, `OAI.SharpPlanar.finiteRestriction_embedding_g`, `OAI.SharpPlanar.tableList_discard_g` and `OAI.SharpPlanar.tail_second_bound_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/FiniteCoordinates.lean (declaration OAI.SharpPlanar.finiteEmbedding_apply)

import Mathlib
import Definitions.hex_de.hex_2c.Def_OAIQ098G010

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open scoped BigOperators ENNReal
namespace SharpPlanar
section
variable {ι : Type*} [Fintype ι]
  (e : ι → Node × Bool) (he : Function.Injective e)
lemma finiteEmbedding_apply_g (x : L1Finite ι) (i : Node × Bool) :
    finiteEmbedding e x i = ∑ j, if e j=i then x j else 0 := by
  sorry
end
end SharpPlanar

end OAI
end
