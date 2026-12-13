-- Prove2me | Theorems.hex_0e.hex_fa.Thm_KLP2012_Bridges_refractionSlopeBoundaryComparison
-- name    : KLP2012.Bridges.refractionSlopeBoundaryComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:13:43.929809+00:00
-- url     : https://prove2.me/theorems/0efa0e20-a841-52fa-bc90-f502f4cba3e6
-- title:
--   A fitted spectral payout slope cannot rise above one
-- statement:
--   Differentiate the signed spectrum and propagate the right-boundary curvature sign by single-crossing damping, then use the limiting fitted slope.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.refractionSlopeBoundaryComparison (μ : Measure ℝ) (v G g : ℝ → ℝ) (b c : ℝ)
    (hm : Measurable G) (hg : AntitoneOn g (Ioi (0:ℝ)))
    (hG : ∀ t>0,G t=t*g t)
    (hI : ∀ x>b, IntegrableOn (fun t=>Real.exp (-x*t)*G t) (Ioi (0:ℝ)) μ)
    (hJ : ∀ x>b, IntegrableOn (fun t=>t*(Real.exp (-x*t)*G t)) (Ioi (0:ℝ)) μ)
    (hV : ∀ x>b,deriv v x=∫ t in Ioi (0:ℝ),Real.exp (-x*t)*G t ∂μ)
    (hc : c≤0)
    (hlim : Tendsto (deriv (deriv v)) (𝓝[>] b) (𝓝 c))
    (hB : Tendsto (deriv v) (𝓝[>] b) (𝓝 1)) :
    ∀ x>b,deriv v x≤1  := by sorry
