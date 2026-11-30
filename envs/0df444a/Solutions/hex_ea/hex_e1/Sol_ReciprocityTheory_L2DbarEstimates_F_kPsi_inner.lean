-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.kPsi_inner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T14:28:07.061096+00:00
-- url     : https://prove2.me/submissions/8480c5ff-ca92-47de-8950-6804add404d3

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_bc.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_Localization_KPsiHasCompactSupport
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n) (ph : M → ℝ)
    (φ : M → ℂ) (j k : Fin n) (v : V n) (x : M) :
    (ENNReal.ofReal (Real.exp (-ph x))).toReal • ⟪kPsi n z ph φ j k x, v⟫_ℂ =
      v k * db n z j φ x - v j * db n z k φ x := by
  have h1 : (Real.exp (-ph x) : ℂ) * (Real.exp (ph x) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [kPsi, bas, inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left,
    Complex.conj_ofReal, Complex.conj_conj, map_one, one_mul, Complex.real_smul]
  linear_combination (v k * db n z j φ x - v j * db n z k φ x) * h1
end ReciprocityTheory.L2DbarEstimates.F
