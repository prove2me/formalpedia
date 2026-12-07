-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.FTD.haar_Lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:16:01.54558+00:00
-- url     : https://prove2.me/submissions/e4191eec-3048-4b93-bb05-f32fa980e729

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.FTD
theorem _root_.solution : ∃ c : ℝ, 0 < c ∧ ∀ F : V m n → ℂ, Continuous F →
    ∫ y : Fin m → Fin n → ℂ, F (Lc y) = (c : ℂ) * ∫ w, F w := by
  haveI : (volume : Measure (Fin m → Fin n → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (Measure.map (Lc (m := m) (n := n)) volume).IsAddHaarMeasure :=
    (Lc (m := m) (n := n)).isAddHaarMeasure_map volume
  have hmap := Measure.isAddLeftInvariant_eq_smul (Measure.map (Lc (m := m) (n := n)) volume)
    (volume : Measure (V m n))
  set c := (Measure.map (Lc (m := m) (n := n)) volume).addHaarScalarFactor (volume : Measure (V m n)) with hc
  refine ⟨(c : ℝ), NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _), fun F _ => ?_⟩
  calc ∫ y, F (Lc y) = ∫ w, F w ∂(Measure.map (Lc (m := m) (n := n)) volume) :=
        (integral_map_equiv (Lc (m := m) (n := n)).toHomeomorph.toMeasurableEquiv F).symm
    _ = ∫ w, F w ∂(c • (volume : Measure (V m n))) := by rw [← hmap]
    _ = (c : ℂ) * ∫ w, F w := by
        rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end PositivityTheory.Rg.Sw.Glob.FTD
