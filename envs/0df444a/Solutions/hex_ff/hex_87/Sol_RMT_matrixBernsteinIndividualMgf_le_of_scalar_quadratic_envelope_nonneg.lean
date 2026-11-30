-- Prove2me | solution 1 for RMT.matrixBernsteinIndividualMgf_le_of_scalar_quadratic_envelope_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:05:27.989614+00:00
-- url     : https://prove2.me/submissions/24770f55-5686-409c-991b-c2982d367af6

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
import Theorems.hex_37.hex_7b.Thm_RMT_matrixBernsteinIndividualMgf_le_of_quadratic_envelope_nonneg
import Theorems.hex_bc.hex_a0.Thm_RMT_matrixBernstein_quadratic_envelope_ae_of_spectral_envelope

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
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) {K l g : ℝ}
    (hg : 0 ≤ g) (hK : 0 ≤ K)
    (h_exp_int : Integrable (fun ω => NormedSpace.exp (l • X i ω)) μ)
    (h_X_int : Integrable (X i) μ)
    (h_X2_int : Integrable (fun ω => (X i ω) ^ 2) μ)
    (h_mean_zero : ∫ ω, X i ω ∂μ = 0)
    (hX_symmetric : ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (h_norm_bound : ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ K)
    (hscalar : ∀ x : ℝ, |x| ≤ K → Real.exp (l * x) ≤ 1 + l * x + g * x ^ 2) :
    matrixBernsteinIndividualMgf μ X l i ≤
      NormedSpace.exp (g • ∫ ω, (X i ω) ^ 2 ∂μ) := by
  exact matrixBernsteinIndividualMgf_le_of_quadratic_envelope_nonneg μ X i
    hg h_exp_int h_X_int h_X2_int h_mean_zero hX_symmetric
    (matrixBernstein_quadratic_envelope_ae_of_spectral_envelope i hK hX_symmetric
      h_norm_bound hscalar)
end RMT
