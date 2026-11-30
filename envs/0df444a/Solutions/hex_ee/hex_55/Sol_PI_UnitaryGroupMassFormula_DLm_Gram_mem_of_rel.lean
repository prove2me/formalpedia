-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.mem_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:20:27.945859+00:00
-- url     : https://prove2.me/submissions/7d14ecd8-bec8-4352-b44a-1dcff9f39c2d

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_2f.hex_27.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_unipotent_normal_unitary
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b : B.Mat k r} (h : Rel z z' a b) :
    ∃ x ∈ C2.N0set k r z, ∃ y ∈ C2.N0set k r z', b = x * a * y := by
  obtain ⟨n, hn, m, hm, n', hn', m', hm', c, hc, c', hc', hb, ha⟩ := h
  have Gz := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz
  have Gz' := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z' hz'
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  have hcu := Wz.unit c hc
  have hcu' := Wz'.unit c' hc'
  have hmu := Gz.unit m hm
  have hmu' := Gz'.unit m' hm'
  have K : m * c⁻¹ * a * c'⁻¹ * m'⁻¹ = a := by
    calc m * c⁻¹ * a * c'⁻¹ * m'⁻¹ = m * c⁻¹ * (c * (m⁻¹ * a * m') * c') * c'⁻¹ * m'⁻¹ := by rw [ha]
      _ = a := by
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv_cancel_left c' _ hcu', Matrix.mul_nonsing_inv m' hmu', Matrix.mul_one,
          Matrix.nonsing_inv_mul_cancel_left c _ hcu, Matrix.mul_nonsing_inv_cancel_left m _ hmu]
  have hP : c * n⁻¹ * c⁻¹ ∈ C2.N0set k r z := unipotent_normal_unitary hz hc (Gz.inv_mem n hn)
  have hX : c * m * c⁻¹ ∈ C2.N0set k r z := unipotent_normal_unitary hz hc hm
  have hY : c'⁻¹ * m'⁻¹ * c' ∈ C2.N0set k r z' := by
    have := unipotent_normal_unitary hz' (Wz'.inv_mem c' hc') (Gz'.inv_mem m' hm')
    rwa [Matrix.nonsing_inv_nonsing_inv c' hcu'] at this
  have hQ : c'⁻¹ * n' * c' ∈ C2.N0set k r z' := by
    have := unipotent_normal_unitary hz' (Wz'.inv_mem c' hc') hn'
    rwa [Matrix.nonsing_inv_nonsing_inv c' hcu'] at this
  refine ⟨c * n⁻¹ * c⁻¹ * (c * m * c⁻¹), Gz.mul_mem _ hP _ hX, c'⁻¹ * m'⁻¹ * c' * (c'⁻¹ * n' * c'),
    Gz'.mul_mem _ hY _ hQ, ?_⟩
  calc b = c * (n⁻¹ * a * n') * c' := hb
    _ = c * (n⁻¹ * (m * c⁻¹ * a * c'⁻¹ * m'⁻¹) * n') * c' := by rw [K]
    _ = c * n⁻¹ * c⁻¹ * (c * m * c⁻¹) * a * (c'⁻¹ * m'⁻¹ * c' * (c'⁻¹ * n' * c')) := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hcu,
          Matrix.mul_nonsing_inv_cancel_left _ _ hcu']
end PI.UnitaryGroupMassFormula.DLm.Gram
