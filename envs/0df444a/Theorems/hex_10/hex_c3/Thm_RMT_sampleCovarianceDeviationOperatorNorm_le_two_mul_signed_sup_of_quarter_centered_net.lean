-- Prove2me | Theorems.hex_10.hex_c3.Thm_RMT_sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
-- name    : RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:58.16315+00:00
-- url     : https://prove2.me/theorems/10c3e4be-ee6f-5214-95b0-2678f78ace21
-- title:
--   RMT: sample Covariance Deviation Operator Norm le two mul signed sup of quarter centered net
-- statement:
--   The RMT construction uses the sample Covariance Deviation Operator Norm le two mul signed sup of quarter centered net property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1099-L1145
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1099-L1145

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.sampleCovarianceDeviationOperatorNorm_le_two_mul_signed_sup_of_quarter_centered_net
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hN : N.domainNet.Nonempty) :
    sampleCovarianceDeviationOperatorNorm A ≤
      2 * (N.signedDomain.sup'
        (hN.product ⟨true, Finset.mem_univ true⟩)
        (signedSampleCovarianceDeviationValue A)) := by sorry
