-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.rhoF_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:49:59.612996+00:00
-- url     : https://prove2.me/submissions/a296f4ab-a6aa-4bf9-8343-f18987bee8af

import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Theorems.hex_38.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_densF_pos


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
theorem _root_.solution (x0 : Frame X.Ψ r) (Fp : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ) (bb : ℝ) {z : V (nd X)}
    (hz : z ∈ OmF X x0) :
    rhoF X x0 Fp ψ bb z = densF X x0 z * (Real.exp (-(phla X Fp (cpt X x0 z) + ψ (cpt X x0 z))) /
      kaF X x0 bb z) := by
  unfold rhoF kaF
  rw [Real.exp_add, Real.exp_add, Real.exp_log (densF_pos X x0 hz), div_eq_mul_inv, ← Real.exp_neg,
    show -(-bb * rhF X x0 z) = bb * rhF X x0 z by ring]
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
