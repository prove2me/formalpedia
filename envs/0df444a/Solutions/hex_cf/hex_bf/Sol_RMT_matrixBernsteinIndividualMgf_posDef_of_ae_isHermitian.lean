-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_posDef_of_ae_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:35.495086+00:00
-- url     : https://prove2.me/submissions/07e5e2a9-196a-4017-8a23-63c7654f0b76

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_13.hex_53.Thm_RMT_integral_exp_posDef_of_ae_isHermitian
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply
attribute [local simp] Matrix.singularValues_toEuclideanLin
attribute [local simp] Matrix.traceRightMulLinearMap_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
namespace RMT
theorem _root_.solution {n N : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {l : ℝ} (i : Fin N)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ) :
    (matrixBernsteinIndividualMgf μ X l i).PosDef := by
  have hl_self : IsSelfAdjoint l := by
    rw [isSelfAdjoint_iff]
    simp
  have hZ_symmetric : ∀ᵐ ω ∂μ, (l • X i ω).IsHermitian :=
    hX_symmetric.mono fun _ hω => hω.smul hl_self
  simpa [matrixBernsteinIndividualMgf] using
    integral_exp_posDef_of_ae_isHermitian
      (μ := μ) (Z := fun ω => l • X i ω) hZ_symmetric h_exp_int
end RMT
