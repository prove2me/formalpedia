-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains.hfun_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:31.906758+00:00
-- url     : https://prove2.me/submissions/ddc76d2c-847a-46e8-87dc-6e856f2f360c

import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_73.hex_e2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FractionalSliceDomains
import Theorems.hex_2b.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_FD_FractionalSliceDomains_tube_dom
import Theorems.hex_0c.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_flow_differentiable
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex MajorantConjugateTransfer TwoSidedBoostBounds
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
variable {r : ℕ} (X : Data E r)
variable {ξ : Fin r → E} {x : Frame X.Ψ r} {n : ℕ} (ω : Module.Basis (Fin n) ℝ (X.Ψ → ℝ))
namespace ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
theorem _root_.solution (P : Frame X.Ψ r → ℂ) (la : Wt X.Ψ r) (hP : X.IsSec la P) (hx : x ∈ X.dom)
    (hξ : X.IsIso ξ) :
    DifferentiableOn ℂ (hfun X P ξ x ω) (ReciprocityTheory.L2DbarEstimates.Y.tube n (Om X ξ x ω)) := by
  have hL : Differentiable ℂ (fun t : Fin n → ℂ => fun τ : X.Ψ => ∑ j, t j * (ω j τ : ℂ)) := by
    refine differentiable_pi.2 fun τ => ?_
    exact Differentiable.fun_sum fun j _ => (differentiable_apply j).mul (differentiable_const _)
  have hF : Differentiable ℂ (fun t : Fin n → ℂ => X.flow ξ (fun τ => ∑ j, t j * (ω j τ : ℂ)) x) :=
    (FlowMeanContinuity.flow_differentiable X ξ x).comp hL
  exact hP.1.comp hF.differentiableOn (fun t ht => tube_dom X ω hx hξ ht)
end ReciprocityTheory.ChartRestriction.G.FD.FractionalSliceDomains
