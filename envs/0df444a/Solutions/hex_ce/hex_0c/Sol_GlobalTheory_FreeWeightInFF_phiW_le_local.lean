-- Prove2me | solution 1 for GlobalTheory.FreeWeightInFF.phiW_le_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:32:55.44058+00:00
-- url     : https://prove2.me/submissions/e1a3d923-db1a-4327-9393-32dd7616c390

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_05.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurablePhi
import Definitions.hex_16.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormLeOfDet
import Definitions.hex_32.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FinMuUnconditional
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SquareIntegrableSingularMetricOrderOne
import Theorems.hex_59.hex_e0.Thm_GlobalTheory_FreeWeightInFF_phiW_of_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_28.hex_9d.Thm_GlobalTheory_Up_DivMetricPf_exp_neg_phla
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_Up_phla_add_nsmul
import Theorems.hex_e7.hex_3c.Thm_GlobalTheory_Up_pnorm_sq_eq_exp
import Theorems.hex_e9.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_exp_neg_phla
import Theorems.hex_57.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_exp_neg_phla
import Theorems.hex_51.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_phla_add_nsmul
import Theorems.hex_f6.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PoinPf_exp_neg_phla
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FreeWeightInFF
open Filter GlobalTheory.Up GlobalTheory.Up.DivInFFPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (Xa : ArchInM X) (Fl : FlatM X Xa) (G : Wt X.Ψ r)
namespace GlobalTheory.FreeWeightInFF
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (h : Frame X.Ψ r → ℂ) {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    phiW Xa Fl G n h x ≤
      ENNReal.ofReal (X.nfac G x ^ 2 * (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ))) *
        ENNReal.ofReal (‖h x‖ ^ 2 * (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-((n : ℝ) - 1 / 2))) := by
  refine le_of_eq ?_
  have hw : ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 = Real.exp (-phla X Xa.L x) * ∑ k, ‖Xa.w k x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.Up.pnorm_sq_eq_exp hx Xa.L (Xa.w k)
  have hs : ∑ k, X.pnorm Xa.L (Fl.s k) x ^ 2 = Real.exp (-phla X Xa.L x) * ∑ k, ‖Fl.s k x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.Up.pnorm_sq_eq_exp hx Xa.L (Fl.s k)
  have he : Real.exp (-phla X (G + n • Xa.L) x) =
      Real.exp (-phla X G x) * Real.exp (-phla X Xa.L x) ^ n := by
    rw [GlobalTheory.Up.phla_add_nsmul hx, neg_add, Real.exp_add, ← Real.exp_nat_mul, mul_neg]
  have hL := Real.exp_pos (-phla X Xa.L x)
  have hA : 0 ≤ ∑ k, ‖Xa.w k x‖ ^ 2 := by positivity
  have hB : 0 ≤ ∑ k, ‖Fl.s k x‖ ^ 2 := by positivity
  have key : Real.exp (-phla X Xa.L x) ^ n * (Real.exp (-phla X Xa.L x) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-phla X Xa.L x) ^ (-((n : ℝ) - 1 / 2))) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL, ← Real.rpow_add hL]
    convert Real.rpow_zero _ using 2
    ring
  have hp : 0 ≤ Real.exp (-phla X G x) * (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
  rw [phiW_of_mem Xa Fl G n h hx, GlobalTheory.Up.pnorm_sq_eq_exp hx (G + n • Xa.L) h, hw, hs, he,
    Real.mul_rpow hL.le hA, Real.mul_rpow hL.le hB, ← GlobalTheory.Up.DivMetricPf.exp_neg_phla hx G,
    ← ENNReal.ofReal_mul hp]
  congr 1
  generalize Real.exp (-phla X Xa.L x) = c at key ⊢
  linear_combination (Real.exp (-phla X G x) * (∑ k, ‖Xa.w k x‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖h x‖ ^ 2 *
    (∑ k, ‖Fl.s k x‖ ^ 2) ^ (-((n : ℝ) - 1 / 2))) * key
end GlobalTheory.FreeWeightInFF
