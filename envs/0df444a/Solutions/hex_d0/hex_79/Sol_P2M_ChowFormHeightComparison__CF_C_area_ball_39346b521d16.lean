-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_area_ball_39346b521d16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:03.343573+00:00
-- url     : https://prove2.me/submissions/a21204dc-f566-458a-815c-f81b6ceac13d

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_0e.hex_8a.Thm_P2M_ChowFormHeightComparison__CF_C_gram_nonneg_51a1c3ddbc1d
import Theorems.hex_45.hex_b4.Thm_P2M_ChowFormHeightComparison__CF_C_lintegral_line_1e8700a98b52
import Theorems.hex_24.hex_36.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaInjSet_proof_b7c40549850f
import Theorems.hex_09.hex_32.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaInj_proof_d1b6d1f1ca08
import Theorems.hex_a7.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaLocal_proof_f6a9378629ed
import Theorems.hex_26.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphBound_proof_3141fa364ca4
import Theorems.hex_d0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPartition_proof_c31322cd93c6
import Theorems.hex_a6.hex_93.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPiece_proof_78929f66b0bb
import Theorems.hex_a5.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_AreaGraph_proof_a2628c3abbdd
import Theorems.hex_33.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_CauchyBinet_proof_066722d63378
import Theorems.hex_a2.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ChartGramMA_proof_e3fb81211f72
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_d8.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ConeMapAreaOne_proof_8a89c30dc38c
import Theorems.hex_21.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ConeMapArea_proof_81c0189c0201
import Theorems.hex_cc.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FrameJacobianSum_proof_e6c28fac6da2
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaHolomorphic_proof_d91937b5f060
import Theorems.hex_e1.hex_63.Thm_P2M_GroundTheory_Heights__Heights_GraphJacContinuous_proof_b323438eeb5d
import Theorems.hex_d3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalImageNull_proof_bedda1fe3c58
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.Heights₂.Heights Metric Set Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.ChartRestriction.G.Geo (cxHessian maDensity)
open scoped ENNReal ComplexOrder
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
namespace ChowFormHeightComparison₂.CF.C
theorem _root_.solution {n e : ℕ} {ι : Type} [Countable ι] {U D : ι → Set (Fin e → ℂ)}
    {v : ι → (Fin e → ℂ) → (Fin n → ℂ)} {F : EuclideanSpace ℂ (Fin n) → ℝ≥0∞}
    (hUD : ∀ i, IsOpen (U i) ∧ MeasurableSet (D i) ∧ D i ⊆ U i ∧ DifferentiableOn ℂ (v i) (U i))
    (hinj : Set.InjOn (fun q : ι × (Fin e → ℂ) × ℂ => q.2.2 • WithLp.toLp 2 (v q.1 q.2.1))
      {q | q.2.1 ∈ D q.1 ∧ q.2.2 ≠ 0}) (h0 : ∀ i, ∀ x ∈ D i, v i x ≠ 0)
    (hm : Measurable F) (hF : ∀ t : ℂ, t ≠ 0 → ∀ x, F (t • x) = F x) :
    ∫⁻ y in ball 0 1 ∩ (fun q : ι × (Fin e → ℂ) × ℂ => q.2.2 • WithLp.toLp 2 (v q.1 q.2.1)) ''
        {q | q.2.1 ∈ D q.1 ∧ q.2.2 ≠ 0}, F y ∂(Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)) =
      Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ)
          {y : EuclideanSpace ℂ (Fin n) | ‖y‖ < 1 ∧ ∀ j : Fin n, e + 1 ≤ (j : ℕ) → y j = 0} *
        ∑' i, ∫⁻ x in D i, F (WithLp.toLp 2 (v i x)) * ENNReal.ofReal (fsDens (v i) x) := by
  have hA := ConeMapArea.proof (ConeMapAreaOne.proof (AreaFormulaInj.proof (AreaFormulaInjSet.proof
    AreaFormulaLocal.proof))) n e ι U D v _ hUD hinj (hm.indicator (measurableSet_ball (x := 0) (ε := 1)))
  have hc0 : ENNReal.ofReal (Real.pi ^ (e + 1) / ((e + 1).factorial : ℝ)) ≠ 0 := by
    have := Real.pi_pos
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have e1 (i : ι) : ∫⁻ x in D i, ∫⁻ t : ℂ, (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator F
      (t • WithLp.toLp 2 (v i x)) * ENNReal.ofReal (‖t‖ ^ (2 * e) * gramVol (v i) x) =
      ENNReal.ofReal (Real.pi ^ (e + 1) / ((e + 1).factorial : ℝ)) *
        ∫⁻ x in D i, F (WithLp.toLp 2 (v i x)) * ENNReal.ofReal (fsDens (v i) x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun (hUD i).2.1 fun x hx =>
      lintegral_line hF (by simpa using h0 i x hx) (gram_nonneg _ _)
  simp only [e1] at hA
  rw [ENNReal.tsum_mul_left, mul_left_comm, ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top,
    lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball] at hA
  exact hA
end ChowFormHeightComparison₂.CF.C
