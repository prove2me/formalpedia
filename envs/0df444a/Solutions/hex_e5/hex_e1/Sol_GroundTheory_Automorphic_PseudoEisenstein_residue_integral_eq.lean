-- Prove2me | solution 1 for GroundTheory.Automorphic.PseudoEisenstein.residue_integral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:06.189323+00:00
-- url     : https://prove2.me/submissions/7a703788-c351-4968-8fdd-d3b95ac918d3

import Mathlib
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
import Theorems.hex_94.hex_47.Thm_GroundTheory_Global_Elliptic_residue_eq_of_eventuallyEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.PseudoEisenstein
open GroundTheory.Global.Elliptic
namespace GroundTheory.Automorphic.PseudoEisenstein
theorem _root_.solution {α : Type*} [MeasurableSpace α] {μ : Measure α} {F A : ℂ → α → ℂ}
    {R : α → ℂ} {p : ℂ} {ε : ℝ} (hε : 0 < ε) (hR : Integrable R μ)
    (hA : DifferentiableOn ℂ (fun s => ∫ x, A s x ∂μ) (ball p ε))
    (hAint : ∀ s ∈ ball p ε, Integrable (A s) μ)
    (hFA : ∀ s ∈ ball p ε, s ≠ p → ∀ x, F s x = R x * (s - p)⁻¹ + A s x) :
    residue (fun s => ∫ x, F s x ∂μ) p = ∫ x, R x ∂μ := by
  refine residue_eq_of_eventuallyEq (u := fun s => ∫ x, A s x ∂μ)
    (hA.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hε))) ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with s hs hsp
  rw [show (fun x => F s x) = fun x => R x * (s - p)⁻¹ + A s x from funext (hFA s hs hsp),
    integral_add (hR.mul_const _) (hAint s hs), integral_mul_const]
end GroundTheory.Automorphic.PseudoEisenstein
