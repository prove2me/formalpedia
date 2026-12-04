-- Prove2me | solution 1 for PI.AprimeInfW.cayId_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:08.14722+00:00
-- url     : https://prove2.me/submissions/5554a32d-37e9-4d55-b34b-0cca23bf2090

import Mathlib
import Definitions.hex_6d.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiSmoothHolds
import Definitions.hex_77.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfStd
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge Matrix
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra
namespace PI.AprimeInfW
theorem _root_.solution : CayIdU := by
  intro n M hM
  have hdet : IsUnit (M + 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have h1 : (M + 1) * (M + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have h2 : (M + 1)⁻¹ * (M + 1) = 1 := Matrix.nonsing_inv_mul _ hdet
  set A := (M + 1)⁻¹ with hA
  have two : (2 : Matrix (Fin n) (Fin n) ℂ) = (M + 1) * A + (M + 1) * A := by
    rw [h1]
    norm_num
  have e1 : (2 : Matrix (Fin n) (Fin n) ℂ) - (2 : ℂ) • ((M - 1) * A) = (4 : ℂ) • A := by
    rw [two, two_smul, show (4 : ℂ) = 2 + 2 by norm_num, add_smul, two_smul]
    noncomm_ring
  have e2 : (2 : Matrix (Fin n) (Fin n) ℂ) + (2 : ℂ) • ((M - 1) * A) = (4 : ℂ) • (M * A) := by
    rw [two, two_smul, show (4 : ℂ) = 2 + 2 by norm_num, add_smul, two_smul]
    noncomm_ring
  have hinv : ((4 : ℂ) • A)⁻¹ = (4 : ℂ)⁻¹ • (M + 1) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, h2, mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul]
  rw [e1, e2, hinv, smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), one_smul, mul_assoc, h2,
    mul_one]
end PI.AprimeInfW
