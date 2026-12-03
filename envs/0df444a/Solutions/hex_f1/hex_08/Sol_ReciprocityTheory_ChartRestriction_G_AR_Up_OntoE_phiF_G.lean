-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE.phiF_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:27:49.980339+00:00
-- url     : https://prove2.me/submissions/d093a06e-086a-48fc-829c-f8dd3bc31933

import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Theorems.hex_84.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_chi_norm
import Theorems.hex_ce.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoE_phiF_dom
import Theorems.hex_8b.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoS_dom_lact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoS
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE
theorem _root_.solution {la : Wt X.Ψ r} {f0 : Frame X.Ψ r → ℂ} {W : Frame X.Ψ r → ℝ≥0∞}
    (hf0 : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, f0 (lact γ x) = X.χ la γ * f0 x)
    (hW : IsMetricW X la W) : ∀ γ ∈ X.Γ, ∀ x ∈ X.dom, phiF X f0 W (lact γ x) = phiF X f0 W x := by
  intro γ hγ x hx
  rw [phiF_dom X f0 W (dom_lact X hγ hx), phiF_dom X f0 W hx, hf0 γ hγ x hx, hW.2.2 γ hγ x hx,
    norm_mul, chi_norm X la hγ, one_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE
