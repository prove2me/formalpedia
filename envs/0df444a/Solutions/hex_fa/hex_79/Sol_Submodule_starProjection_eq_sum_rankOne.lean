-- Prove2me | solution 1 for Submodule.starProjection_eq_sum_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:11:40.478156+00:00
-- url     : https://prove2.me/submissions/4c3b892c-b4c4-4dc5-ad8b-b15080c2dcda

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic

set_option autoImplicit false
open Module
noncomputable section
open Submodule
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
variable {ι : Type*} [Fintype ι]
theorem _root_.solution (b : OrthonormalBasis ι 𝕜 U) :
    U.starProjection =
      ∑ i : ι, InnerProductSpace.rankOne 𝕜 (b i : E) (b i : E) := by
  exact b.starProjection_eq_sum_rankOne

