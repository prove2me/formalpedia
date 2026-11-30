-- Prove2me | Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
-- name    : EuclideanSpace.real_inner_eq
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:18:58.21037+00:00
-- url     : https://prove2.me/theorems/33defd78-0773-5358-b7c5-9b393443b26e
-- title:
--   Euclidean Space: real inner eq
-- statement:
--   The source theorem `EuclideanSpace.real_inner_eq` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/LinearAlgebra.lean#L66-L69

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

theorem EuclideanSpace.real_inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = ∑ i, x i * y i := by sorry
