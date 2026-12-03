-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.pnorm_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:20:54.59608+00:00
-- url     : https://prove2.me/submissions/ecfd60ea-5e43-4f73-ab2b-da22b973a407

import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_50.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
private theorem bchar_ne_zero_upper_bounds {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (la : Wt X.Ψ r) :
    bchar la b ≠ 0 := by
  unfold bchar
  refine Finset.prod_ne_zero_iff.2 (fun τ _ => Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ ?_))
  have hdet := (hb τ).1
  rw [Matrix.det_of_upperTriangular (by intro a c h; exact (hb τ).2 a c h)] at hdet
  exact Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ _)
end
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (hR : NfacRmulStatement (E := E)) (L : Wt X.Ψ r) {P : Frame X.Ψ r → ℂ}
    (hP : X.IsSec L P) {x : Frame X.Ψ r} (hx : x ∈ X.dom) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) :
    X.pnorm L P (rmul x b) = X.pnorm L P x := by
  have hc := bchar_ne_zero_upper_bounds X hb L
  show ‖P (rmul x b)‖ * X.nfac L (rmul x b) = ‖P x‖ * X.nfac L x
  rw [hR r X L x hx b hb, hP.2.1 x hx b hb, norm_mul, mul_mul_mul_comm,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
