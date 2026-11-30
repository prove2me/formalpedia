-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.rhoF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:49:24.52394+00:00
-- url     : https://prove2.me/submissions/a59e019f-f9d5-4aef-9398-d6474a5bdbfa

import Definitions.hex_a6.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfK
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_f6.hex_34.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPf
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Theorems.hex_cd.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_pnorm_sum_eq
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x0 : Frame X.Ψ r) (Fp L : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ) (bb : ℝ)
    (s : Fin (nd X) → Frame X.Ψ r → ℂ) {z : V (nd X)} (hz : z ∈ OmF X x0)
    (hN : 0 < HE.nsq (fun k w => s k (cpt X x0 w)) z) :
    rhoF X x0 Fp ψ bb z = Real.exp (-psie X x0 Fp L ψ bb z) *
      HE.nsq (fun k w => s k (cpt X x0 w)) z ^ (-(nd X : ℝ)) *
      (∑ k, X.pnorm L (s k) (cpt X x0 z) ^ 2) ^ (nd X : ℝ) := by
  have hc : cpt X x0 z ∈ X.dom := hz
  have hNdef : HE.nsq (fun k w => s k (cpt X x0 w)) z = ∑ k, Complex.normSq (s k (cpt X x0 z)) := rfl
  have hNn : HE.nsq (fun k w => s k (cpt X x0 w)) z ^ (nd X : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
  rw [pnorm_sum_eq X L s hc, ← hNdef, Real.mul_rpow hN.le (Real.exp_pos _).le, ← Real.exp_mul,
    Real.rpow_neg hN.le, mul_assoc, ← mul_assoc _ (HE.nsq (fun k w => s k (cpt X x0 w)) z ^ (nd X : ℝ)),
    inv_mul_cancel₀ hNn, one_mul, ← Real.exp_add]
  unfold rhoF psie
  congr 1
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
