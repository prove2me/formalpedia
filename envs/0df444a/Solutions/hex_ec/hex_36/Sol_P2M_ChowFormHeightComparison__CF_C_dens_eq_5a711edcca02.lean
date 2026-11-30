-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_C_dens_eq_5a711edcca02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:04.182543+00:00
-- url     : https://prove2.me/submissions/b7ea141a-c2ac-491b-804c-ab3f6381782c

import Definitions.hex_84.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapArea
import Definitions.hex_df.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMapAreaOne
import Definitions.hex_1a.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInj
import Definitions.hex_2c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaInjSet
import Definitions.hex_b9.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaFormulaLocal
import Definitions.hex_86.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartGramMA
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Theorems.hex_ba.hex_a7.Thm_P2M_ChowFormHeightComparison__CF_C_cHess_two_mul_398f74d7a0ea
import Theorems.hex_24.hex_36.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaInjSet_proof_b7c40549850f
import Theorems.hex_09.hex_32.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaInj_proof_d1b6d1f1ca08
import Theorems.hex_a7.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AreaFormulaLocal_proof_f6a9378629ed
import Theorems.hex_26.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphBound_proof_3141fa364ca4
import Theorems.hex_d0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPartition_proof_c31322cd93c6
import Theorems.hex_a6.hex_93.Thm_P2M_GroundTheory_Heights__Heights_AreaGraphPiece_proof_78929f66b0bb
import Theorems.hex_a5.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_AreaGraph_proof_a2628c3abbdd
import Theorems.hex_33.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_CauchyBinet_proof_066722d63378
import Theorems.hex_a2.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_ChartGramMA_proof_e3fb81211f72
import Theorems.hex_9b.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_ChartGram_mixedDisc_const_112c4e1043f1
import Theorems.hex_78.hex_93.Thm_P2M_GroundTheory_Heights__Heights_ConeIntegralMass_proof_0af09eb068df
import Theorems.hex_d8.hex_88.Thm_P2M_GroundTheory_Heights__Heights_ConeMapAreaOne_proof_8a89c30dc38c
import Theorems.hex_21.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ConeMapArea_proof_81c0189c0201
import Theorems.hex_cc.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FrameJacobianSum_proof_e6c28fac6da2
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_GraphAreaHolomorphic_proof_d91937b5f060
import Theorems.hex_e1.hex_63.Thm_P2M_GroundTheory_Heights__Heights_GraphJacContinuous_proof_b323438eeb5d
import Theorems.hex_d3.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalImageNull_proof_bedda1fe3c58
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_6c.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_Y_cmpb_cHess_congr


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
theorem _root_.solution {e n : ℕ} {w : (Fin e → ℂ) → Fin n → ℂ} {x : V e}
    (hw : ∀ᶠ y in 𝓝 x.ofLp, DifferentiableAt ℂ w y) (h0 : w x.ofLp ≠ 0) {G : V e → ℂ}
    (hG : G =ᶠ[𝓝 x] fun v => ((Real.log (‖WithLp.toLp 2 (w v.ofLp)‖ ^ 2) : ℝ) : ℂ)) :
    (e.factorial : ℝ) / Real.pi ^ e * (cHess e G x).det.re = fsDens w x.ofLp := by
  obtain ⟨t, ht, hto, hyt⟩ := _root_.eventually_nhds_iff.1 hw
  have han : AnalyticOnNhd ℂ w t := by
    have hd : DifferentiableOn ℂ w t := fun y' hy' => (ht y' hy').differentiableWithinAt
    exact AnalyticOnNhd.pi fun j =>
      ReciprocityTheory.AnForm.Osgood.osgood e t _ hto (differentiableOn_pi.mp hd j)
  have hc : ContDiffAt ℝ 2 (fun y => Real.log ‖WithLp.toLp 2 (w y)‖) x.ofLp := by
    have h1 : ContDiffAt ℝ 2 (fun y => (WithLp.toLp 2 (w y) : EuclideanSpace ℂ (Fin n))) x.ofLp :=
      (PiLp.contDiff_toLp (𝕜 := ℝ)).contDiffAt.comp _ (((han _ hyt).contDiffAt (n := 2)).restrict_scalars ℝ)
    have h2 : (WithLp.toLp 2 (w x.ofLp) : EuclideanSpace ℂ (Fin n)) ≠ 0 := by simpa using h0
    exact (h1.norm ℂ h2).log (norm_ne_zero_iff.2 h2)
  have e1 : (fun v : V e => ((Real.log (‖WithLp.toLp 2 (w v.ofLp)‖ ^ 2) : ℝ) : ℂ)) =
      fun v : V e => ((2 * Real.log ‖WithLp.toLp 2 (w v.ofLp)‖ : ℝ) : ℂ) := by
    funext v
    rw [Real.log_pow]
    norm_num
  rw [ReciprocityTheory.L2DbarEstimates.Y.cmpb_cHess_congr hG, e1,
    cHess_two_mul (ψ := fun y => Real.log ‖WithLp.toLp 2 (w y)‖) hc, fsDens, ← ChartGramMA.proof e n w _ hw h0,
    maDensity, ChartGram.mixedDisc_const, Matrix.det_smul, Fintype.card_fin,
    show (2 : ℂ) ^ e = ((2 ^ e : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, div_pow]
  ring
end ChowFormHeightComparison₂.CF.C
