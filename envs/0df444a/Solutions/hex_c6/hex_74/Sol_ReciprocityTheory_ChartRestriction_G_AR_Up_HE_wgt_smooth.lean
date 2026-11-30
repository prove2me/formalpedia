-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.wgt_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:24:41.179113+00:00
-- url     : https://prove2.me/submissions/2a73a3bc-5ea8-468a-9ecc-9fcfbce4d67a

import Definitions.hex_9d.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfF
import Definitions.hex_88.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfG
import Theorems.hex_94.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_pos
import Theorems.hex_c0.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_nsq_contDiffAt
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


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
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) (k0 : Fin n) :
    ContDiffOn ℝ ∞ (wgt ψ s) {y | y ∈ U ∧ s k0 y ≠ 0} := by
  intro y hy
  obtain ⟨hyU, hy0⟩ := hy
  have hψy : ContDiffAt ℝ ∞ ψ y := hψ.contDiffAt (hU.mem_nhds hyU)
  have hpos : 0 < nsq s y := nsq_pos hy0
  have hl : ContDiffAt ℝ ∞ (fun w => Real.log (nsq s w)) y :=
    (Real.contDiffAt_log.2 hpos.ne').comp y (nsq_contDiffAt hU hs hyU)
  exact (hψy.add (contDiffAt_const.mul hl)).contDiffWithinAt
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
