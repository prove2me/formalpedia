-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_integral_symMeasure_19088cfb9a31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:08:56.51272+00:00
-- url     : https://prove2.me/submissions/afd8b8e6-3625-445e-b057-5a8a4a39c1be

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_36.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_measurable_conjPt_4d8fac23be49


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution {M : Type} [MeasurableSpace M] (dV : Measure M) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : (Ix κ → ℂ) → E} (hG : StronglyMeasurable G) {f : M → Ix κ → ℂ}
    (hf : Measurable f)
    (hi : Integrable (fun y => G (f y)) dV ↔ Integrable (fun y => G (conjPt (f y))) dV) :
    ∫ z, G z ∂IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure f dV =
      (2⁻¹ : ℝ) • ((∫ y, G (f y) ∂dV) + ∫ y, G (conjPt (f y)) ∂dV) := by
  have hg : Measurable (conjPt ∘ f) := ResChiSymMeasure.measurable_conjPt.comp hf
  have iA : Integrable G (dV.map f) ↔ Integrable (fun y => G (f y)) dV :=
    integrable_map_measure hG.aestronglyMeasurable hf.aemeasurable
  have iB : Integrable G (dV.map (conjPt ∘ f)) ↔ Integrable (fun y => G (conjPt (f y))) dV :=
    integrable_map_measure hG.aestronglyMeasurable hg.aemeasurable
  unfold IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  by_cases h : Integrable (fun y => G (f y)) dV
  · rw [integral_add_measure (iA.2 h) (iB.2 (hi.1 h)), integral_map hf.aemeasurable hG.aestronglyMeasurable,
      integral_map hg.aemeasurable hG.aestronglyMeasurable]
    rfl
  · have hn : ¬ Integrable G (dV.map f + dV.map (conjPt ∘ f)) := by
      rw [integrable_add_measure]
      exact fun h' => h (iA.1 h'.1)
    rw [integral_undef hn, integral_undef h, integral_undef (fun h' => h (hi.2 h')), add_zero, smul_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
