-- Prove2me | solution 1 for OrthonormalBasis.norm_sq_eq_sum_sq_inner_left
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:58:04.682417+00:00
-- url     : https://prove2.me/submissions/c185372c-46aa-44b2-afdf-13081aa2b3fd

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

section mkContinuous₂

namespace LinearMap

variable {E F G 𝕜 : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedAddCommGroup G] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 E]
    [FiniteDimensional 𝕜 F] (f : E →ₗ[𝕜] F →ₗ[𝕜] G)

end LinearMap

end mkContinuous₂

open scoped InnerProductSpace

theorem solution {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ⟪x, b i⟫_ℝ ^ 2 := by
  simpa using (OrthonormalBasis.sum_sq_inner_left b x).symm
