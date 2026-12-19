-- Prove2me | solution 1 for DerivativeChainContinuation.sixth9_fast_scalar_gaps
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:17:27.342758+00:00
-- url     : https://prove2.me/submissions/dc03fedc-c5f6-49cc-81a5-a543c25bab61

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
import Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_76.hex_32.Def_DerivativeChainContinuation_Sixth9Scalars
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_90.hex_57.Thm_DerivativeChainContinuation_sixth9_initial_coefficient_bounds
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
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators











theorem real_power_polynomial_pad25 (c : Fin 25 → ℝ) (t : ℂ) :
    realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then c ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial c t := by
  calc
    _=(∑ i : Fin (25+7),((if h : i.val<25 then c ⟨i.val,h⟩ else 0):ℂ)*t^i.val) := by
      unfold realPowerPolynomial
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val<25 <;> simp [hi]
    _=realPowerPolynomial c t := padded_real_power_sum 25 7 c t

theorem sixth9_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth9InverseCoefficients i) t=sixth9InverseCentres i t := by
  fin_cases i
  · rfl
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastTwoPCoeffs t
    exact real_power_polynomial_pad25 sixth9FastTwoPCoeffs t
  · change realPowerPolynomial (fun i : Fin 32 => if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0) t=
      realPowerPolynomial sixth9FastThreePCoeffs t
    exact real_power_polynomial_pad25 sixth9FastThreePCoeffs t



end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth9_branch_certificate (i : Fin 3) :
    (∀ t,sixth9InverseBranches i t=(sixth9Alpha i:ℂ)-(sixth9Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 30 => sixth9InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth9InverseBranches i) (realPowerPolynomial (sixth9InverseCoefficients i)) t)) ∧
    |sixth9Alpha i-sixth9InverseCoefficients i 0|≤1/100000000 ∧
    |sixth9Slope i+sixth9InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth9InverseBranches i)
      (realPowerPolynomial (sixth9InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth9_complete_validated_inverse
  apply certified_polynomial_graph 30 (sixth9InverseCoefficients i) (sixth9InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth9_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le

theorem sixth9_branch_scalar_bounds (i : Fin 3) :
    sixth9AlphaLower i<sixth9Alpha i ∧ sixth9Alpha i<sixth9AlphaUpper i ∧
    sixth9SlopeLower i<sixth9Slope i ∧ sixth9Slope i<sixth9SlopeUpper i := by
  obtain ⟨ha,hA,hb,hB⟩:=sixth9_initial_coefficient_bounds i
  have hα:=abs_le.mp (sixth9_branch_certificate i).2.1
  have hb':=abs_le.mp (sixth9_branch_certificate i).2.2.1
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩




end DerivativeChainContinuation


set_option autoImplicit false
namespace DerivativeChainContinuation




theorem sixth_unit_octic_scalar_bounds :
    2886/1000<sixthUnitOcticAlpha ∧ sixthUnitOcticAlpha<2887/1000 ∧
    1933/1000<sixthUnitOcticSlope ∧ sixthUnitOcticSlope<1934/1000 := by
  have hs:=Real.sq_sqrt (by norm_num : (0:ℝ)≤429)
  have hp:=Real.sqrt_nonneg 429
  dsimp [sixthUnitOcticAlpha,sixthUnitOcticSlope]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩




end DerivativeChainContinuation

theorem solution (i : Fin 3) (hi : i≠0) :
    0≤ sixth9Alpha i ∧ sixthUnitOcticAlpha<sixth9Alpha i ∧
    3*sixthUnitOcticAlpha<8*sixth9Alpha i/3 ∧
    sixth9Slope i-sixthUnitOcticSlope+18/125+sixth9CorrectionBudget i<
      (sixth9Alpha i-sixthUnitOcticAlpha)*(3/5) ∧
    2*sixth9Slope i/3-sixthUnitOcticSlope+4*sixth9CorrectionBudget i/3<
      (8*sixth9Alpha i/3-3*sixthUnitOcticAlpha)*(3/5) := by
  have hin:=sixth_unit_octic_scalar_bounds
  have hout:=sixth9_branch_scalar_bounds i
  fin_cases i
  · exact (hi rfl).elim
  · norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at hout
    change 0≤ sixth9Alpha 1 ∧ sixthUnitOcticAlpha<sixth9Alpha 1 ∧
      3*sixthUnitOcticAlpha<8*sixth9Alpha 1/3 ∧
      sixth9Slope 1-sixthUnitOcticSlope+18/125+(31/100)<
        (sixth9Alpha 1-sixthUnitOcticAlpha)*(3/5) ∧
      2*sixth9Slope 1/3-sixthUnitOcticSlope+4*(31/100)/3<
        (8*sixth9Alpha 1/3-3*sixthUnitOcticAlpha)*(3/5)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · norm_num [sixth9AlphaLower,sixth9AlphaUpper,sixth9SlopeLower,sixth9SlopeUpper] at hout
    change (3886/25:ℝ)<sixth9Alpha 2 ∧ sixth9Alpha 2<155441/1000 ∧
      (6187/250:ℝ)<sixth9Slope 2 ∧ sixth9Slope 2<24749/1000 at hout
    change 0≤ sixth9Alpha 2 ∧ sixthUnitOcticAlpha<sixth9Alpha 2 ∧
      3*sixthUnitOcticAlpha<8*sixth9Alpha 2/3 ∧
      sixth9Slope 2-sixthUnitOcticSlope+18/125+(9/20)<
        (sixth9Alpha 2-sixthUnitOcticAlpha)*(3/5) ∧
      2*sixth9Slope 2/3-sixthUnitOcticSlope+4*(9/20)/3<
        (8*sixth9Alpha 2/3-3*sixthUnitOcticAlpha)*(3/5)
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
