-- Prove2me | Theorems.hex_43.hex_ff.Thm_LinearMap_singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
-- name    : LinearMap.singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:11:37.047269+00:00
-- url     : https://prove2.me/theorems/43ffaebe-67be-5730-bfd3-280bcc791114
-- title:
--   Linear Map: singular Quotient le singular Values of mem gram trailing Eigen Subspace
-- statement:
--   On the trailing eigenspace of the Gram operator `T†T`, every nonzero vector has singular quotient
--   at most the indexed singular value. This is the singular-value analogue of the trailing-subspace
--   Rayleigh bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1346-L1362
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1346-L1362

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

theorem LinearMap.singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i)
    (hx0 : x ≠ 0) :
    singularQuotient T x ≤ T.singularValues i := by sorry
