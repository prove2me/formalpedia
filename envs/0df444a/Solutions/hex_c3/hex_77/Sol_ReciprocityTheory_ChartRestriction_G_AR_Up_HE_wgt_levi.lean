-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.wgt_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:36.190699+00:00
-- url     : https://prove2.me/submissions/b0f8ef85-8bdf-41f6-b5ad-aaadfaf9dc8f

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
import Theorems.hex_c0.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_contDiffAt
import Theorems.hex_d6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_isOpen_punct
import Theorems.hex_43.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_two_le_inf
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq
import Theorems.hex_98.hex_47.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_add
import Theorems.hex_cb.hex_36.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_ofReal_const_mul
import Theorems.hex_64.hex_1e.Thm_ReciprocityTheory_L2DbarEstimates_contDiffOn_of_differentiableOn
import Theorems.hex_a5.hex_0c.Thm_ReciprocityTheory_L2DbarEstimates_lseV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric Filter Complex
open scoped ContDiff ComplexConjugate
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) {ψ : V n → ℝ} (hψ : ContDiffOn ℝ ∞ ψ U) {s : Fin n → V n → ℂ}
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n) {y : V n} (hy : y ∈ U) (hy0 : s k0 y ≠ 0)
    (ξ : Fin n → ℂ) :
    (leviV n (fun w => (ψ w : ℂ)) y ξ).re ≤ (leviV n (fun w => (wgt ψ s w : ℂ)) y ξ).re := by
  have hU' := isOpen_punct hU (hs k0)
  have h1 : ContDiffAt ℝ 2 ψ y := (hψ.contDiffAt (hU.mem_nhds hy)).of_le two_le_inf
  have h2 : ContDiffAt ℝ 2 (fun w => Real.log (nsq s w)) y :=
    ((nsq_contDiffAt hU hs hy).log (nsq_pos hy0).ne').of_le two_le_inf
  have e1 : (fun w => (wgt ψ s w : ℂ)) = fun w => ((ψ w + (n : ℝ) * Real.log (nsq s w) : ℝ) : ℂ) := rfl
  rw [e1, Y.LocalMaximumSecondDerivative.leviV_ofReal_add h1 (contDiffAt_const.mul h2),
    Y.LocalMaximumSecondDerivative.leviV_ofReal_const_mul (n : ℝ) h2]
  have hlse : 0 ≤ (leviV n (fun w => (Real.log (nsq s w) : ℂ)) y ξ).re := lseV n n _ (fun k w => Complex.normSq (s k w)) hU'
    (fun k => Or.inr ⟨s k, ((contDiffOn_of_differentiableOn n (s k) U hU (hs k)).of_le two_le_inf).mono
      (fun w hw => hw.1), fun _ _ => rfl⟩)
    (fun w hw => nsq_pos hw.2) y ⟨hy, hy0⟩ ξ
  rw [Complex.add_re, Complex.re_ofReal_mul]
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hlse]
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
