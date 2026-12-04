-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_eq_smul_map_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:24:06.913925+00:00
-- url     : https://prove2.me/submissions/609224f4-a698-4040-9397-eaad80e6b67d

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
import Theorems.hex_75.hex_1e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_continuous_retractOne
import Theorems.hex_e6.hex_80.Thm_GroundTheory_Automorphic_CuspidalSpectrum_image_mul_centralSection_eq
import Theorems.hex_d5.hex_6c.Thm_GroundTheory_Automorphic_Reduction_exists_measure_eq_mul_measure_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (μA : Measure (AdelicGLn.AdelicGL K n)) [μA.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      μ = c • Measure.map retractOne (μA.restrict (detModule K n ⁻¹' posRealUnitInterval)) := by
  obtain ⟨c, hc, hμ⟩ := exists_measure_eq_mul_measure_image hn μ μA
  have heq : μ = c • Measure.map retractOne (μA.restrict (detModule K n ⁻¹' posRealUnitInterval)) := by
    ext E hE
    rw [hμ E hE, image_mul_centralSection_eq hn, Measure.smul_apply,
      Measure.map_apply continuous_retractOne.measurable hE,
      Measure.restrict_apply (continuous_retractOne.measurable hE), smul_eq_mul]
  refine ⟨c, ?_, hc, heq⟩
  rintro rfl
  apply isOpen_univ.measure_ne_zero μ univ_nonempty
  rw [heq, zero_smul, Measure.coe_zero, Pi.zero_apply]
end GroundTheory.Automorphic.CuspidalSpectrum
