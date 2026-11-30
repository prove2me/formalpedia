-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.firstMinimum_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:23:55.792193+00:00
-- url     : https://prove2.me/submissions/f28617b7-006f-4a24-9f80-e5b62ee77b64

import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_88.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfC
import Definitions.hex_61.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfA
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_80.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlagSpanBounds
import Definitions.hex_c3.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ModeHalfStatementPfB
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Theorems.hex_f4.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_maj_near
import Theorems.hex_9b.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_minimumSq_nonneg
import Theorems.hex_27.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_minimumSq_two_sided_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst
open NumberField ReciprocityTheory.ChartRestriction.G.FD Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
set_option maxHeartbeats 400000
open Topology Filter
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst
theorem _root_.solution (X : Data E r) : ContinuousOn X.la1 X.dom := by
  intro x0 hx0
  have hsq : ContinuousWithinAt X.firstMinimumSq X.dom x0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨L, hL⟩ : ∃ L, X.firstMinimumSq x0 = L := ⟨_, rfl⟩
    have hL0 : 0 ≤ L := hL ▸ ReciprocityTheory.ChartRestriction.G.FD.MinimumGrowthBounds.minimumSq_nonneg X hx0
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ε / (2 * (L + 1)) := ⟨_, rfl⟩
    have hq : 0 < q := by rw [hqdef]; positivity
    have hqL : q * L < ε := by
      rw [hqdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = 1 + q := ⟨_, rfl⟩
    have hκ : 1 < κ := by linarith
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (maj_near X hx0 hκ)
    refine ⟨δ, hδ, fun w hwd hdist => ?_⟩
    have hcmp := hball hdist hwd
    obtain ⟨b1, b2⟩ := ReciprocityTheory.ChartRestriction.G.FD.MinimumGrowthBounds.minimumSq_two_sided_bounds X hx0 hwd (inv_nonneg.2 (by linarith))
      (by linarith) (fun τ v => (hcmp τ v).1) (fun τ v => (hcmp τ v).2)
    rw [hL] at b1 b2
    have hk : (κ - 1) * L < ε := by rw [hκdef, add_sub_cancel_left]; exact hqL
    have hk1 : (1 - κ⁻¹) * L ≤ (κ - 1) * L := by
      apply mul_le_mul_of_nonneg_right _ hL0
      have hκ0 : κ ≠ 0 := by linarith
      rw [show 1 - κ⁻¹ = (κ - 1) * κ⁻¹ by field_simp]
      exact mul_le_of_le_one_right (by linarith) (inv_le_one_of_one_le₀ hκ.le)
    rw [hL, Real.dist_eq, abs_lt]
    constructor
    · linarith
    · linarith
  exact (Real.continuous_sqrt.continuousAt).comp_continuousWithinAt hsq
end ReciprocityTheory.ChartRestriction.G.AR.Inst
