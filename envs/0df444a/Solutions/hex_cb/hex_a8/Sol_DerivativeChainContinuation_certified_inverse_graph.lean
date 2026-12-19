-- Prove2me | solution 1 for DerivativeChainContinuation.certified_inverse_graph
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:55:54.746753+00:00
-- url     : https://prove2.me/submissions/06c3bb9b-0543-4e44-b943-61999e7c5d50

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_1b.hex_a4.Thm_DerivativeChainContinuation_second_remainder_bounds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology Set
namespace DerivativeChainContinuation

theorem holomorphic_real_derivative (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hreal : ∀ x : ℝ,|x| < R → (f (x:ℂ)).im=0) : (deriv f 0).im=0 := by
  have hz : (0:ℂ) ∈ Metric.ball 0 R := by simpa using hR
  have hd := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  have hI := (hd.hasDerivAt.const_mul Complex.I).real_of_complex
  have he : (fun x : ℝ => (Complex.I*f (x:ℂ)).re) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hR] with x hx
    have hx' : |x| < R := by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    simp [Complex.mul_re,hreal x hx']
  have hzero := hI.congr_of_eventuallyEq he.symm
  have hv := hzero.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simpa [Complex.mul_re] using hv


end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter Topology Set
namespace DerivativeChainContinuation



theorem second_remainder_identity (f : ℂ → ℂ) (t : ℂ) :
    f t=f 0+t*deriv f 0+t^2*secondHolomorphicRemainder f t := by
  have h1 := sub_smul_dslope f 0 t
  have h2 := sub_smul_dslope (dslope f 0) 0 t
  simp only [sub_zero,smul_eq_mul,dslope_same] at h1 h2
  dsimp [secondHolomorphicRemainder]
  linear_combination -h1-t*h2


end DerivativeChainContinuation

theorem solution (W P Q : ℂ → ℂ) (a b M : ℝ)
    (hW : DifferentiableOn ℂ W (Metric.ball 0 2))
    (hP : Differentiable ℂ P) (hQ : DifferentiableAt ℂ Q 0)
    (hidentity : ∀ t,P t=(a:ℂ)+(b:ℂ)*t+t^2*Q t)
    (hnear : ∀ t : ℂ,‖t‖ < 2 → ‖W t-P t‖ ≤ M)
    (hrealW : ∀ x : ℝ,|x| < 2 → (W (x:ℂ)).im=0)
    (hrealP : ∀ x : ℝ,(P (x:ℂ)).im=0) :
    (∀ t,W t=(certifiedGraphAlpha W:ℂ)-(certifiedGraphSlope W:ℂ)*t+
      t^2*(Q t+certifiedGraphTail W P t)) ∧
    |certifiedGraphAlpha W-a| ≤ M ∧ |certifiedGraphSlope W+b| ≤ M ∧
    DifferentiableOn ℂ (certifiedGraphTail W P) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖ < 2 → ‖certifiedGraphTail W P t‖ ≤ M) ∧
    (∀ x : ℝ,|x| < 2 → (certifiedGraphTail W P (x:ℂ)).im=0) := by
  let Y : ℂ → ℂ := fun t => W t-P t
  have hY : DifferentiableOn ℂ Y (Metric.ball 0 2) := hW.sub hP.differentiableOn
  have hYr : ∀ x : ℝ,|x|<2 → (Y (x:ℂ)).im=0 := by
    intro x hx
    simp only [Y,Complex.sub_im,hrealW x hx,hrealP x,sub_self]
  have htail := second_remainder_bounds Y 2 M (by norm_num) hY hnear hYr
  have hPderiv : HasDerivAt P (b:ℂ) 0 := by
    have ha : HasDerivAt (fun _ : ℂ => (a:ℂ)) 0 0 := hasDerivAt_const _ _
    have hb : HasDerivAt (fun t : ℂ => (b:ℂ)*t) (b:ℂ) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (b:ℂ)
    have hp : HasDerivAt (fun t : ℂ => t^2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0:ℂ)
    have hm : HasDerivAt (fun t : ℂ => t^2*Q t) 0 0 := by
      simpa using hp.fun_mul hQ.hasDerivAt
    have hd := (ha.fun_add hb).fun_add hm
    have he : P=(fun t : ℂ => (a:ℂ)+(b:ℂ)*t+t^2*Q t) := funext hidentity
    rw [he]
    simpa using hd
  have hzero : (0:ℂ) ∈ Metric.ball 0 2 := by simp
  have hWd := hW.differentiableAt (Metric.isOpen_ball.mem_nhds hzero)
  have hYd : deriv Y 0=deriv W 0-(b:ℂ) := by
    exact (hWd.hasDerivAt.sub hPderiv).deriv
  have hW0 : W 0=(certifiedGraphAlpha W:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hrealW 0 (by norm_num)
  have hWr : deriv W 0=(-(certifiedGraphSlope W):ℂ) := by
    apply Complex.ext <;> simp [certifiedGraphSlope,
      holomorphic_real_derivative W 2 (by norm_num) hW hrealW]
  have hP0 : P 0=(a:ℂ) := by simpa using hidentity 0
  have hM0 : ‖Y 0‖ ≤ M := hnear 0 (by norm_num)
  have hm : MapsTo Y (Metric.ball 0 2) (Metric.closedBall (Y 0) (2*M)) := by
    intro t ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hh := norm_sub_le (Y t) (Y 0)
    have htM := hnear t (by simpa using ht)
    change ‖Y t‖ ≤ M at htM
    linarith
  have hdM : ‖deriv Y 0‖ ≤ M := by
    have hh := Complex.norm_deriv_le_div_of_mapsTo_ball hY hm (by norm_num : (0:ℝ)<2)
    convert hh using 1 <;> ring
  refine ⟨?_,?_,?_,htail.1,?_,htail.2.2⟩
  · intro t
    have hy := second_remainder_identity Y t
    rw [hYd] at hy
    dsimp only [Y] at hy
    rw [hidentity t,hP0,hW0,hWr] at hy
    change W t=_
    dsimp only [certifiedGraphTail]
    push_cast at hy ⊢
    linear_combination hy
  · have hh := Complex.abs_re_le_norm (Y 0)
    simpa [Y,hP0,certifiedGraphAlpha,Complex.sub_re] using hh.trans hM0
  · have hh := Complex.abs_re_le_norm (deriv Y 0)
    have hb := hh.trans hdM
    rw [hYd,hWr] at hb
    simp only [Complex.sub_re,Complex.ofReal_neg,Complex.neg_re,Complex.ofReal_re] at hb
    rw [show -certifiedGraphSlope W-b= -(certifiedGraphSlope W+b) by ring,abs_neg] at hb
    exact hb
  · intro t ht
    have hh := htail.2.1 t ht
    norm_num at hh
    exact hh
