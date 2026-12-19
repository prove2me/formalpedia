-- Prove2me | solution 1 for DerivativeChainPrefixLaws.centeredMomentMatrix_det_moments
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:43:30.818312+00:00
-- url     : https://prove2.me/submissions/69b87ec1-57b8-4064-938c-3538f6f0b108

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
namespace DerivativeChainPrefixLaws
noncomputable section

theorem centeredMomentMatrix_complex_moments {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    centeredMomentMatrix w z u =
      !![((∑ i,w i*‖z i-u‖^2)+(∑ i,(w i:ℂ)*(z i-u)^2).re)/2,
          (∑ i,(w i:ℂ)*(z i-u)^2).im/2;
         (∑ i,(w i:ℂ)*(z i-u)^2).im/2,
          ((∑ i,w i*‖z i-u‖^2)-(∑ i,(w i:ℂ)*(z i-u)^2).re)/2] := by
  let A := ∑ i,w i*(z i-u).re^2
  let B := ∑ i,w i*(z i-u).re*(z i-u).im
  let C := ∑ i,w i*(z i-u).im^2
  have hV : (∑ i,w i*‖z i-u‖^2)=A+C := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  have hR : (∑ i,(w i:ℂ)*(z i-u)^2).re=A-C := by
    simp only [Complex.re_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    ring
  have hI : (∑ i,(w i:ℂ)*(z i-u)^2).im=2*B := by
    simp only [Complex.im_sum,B,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,zero_add]
    ring
  have hM : centeredMomentMatrix w z u=!![A,B;B,C] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [centeredMomentMatrix,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
        planarVector,A,B,C,pow_two,mul_assoc,mul_comm]
  rw [hM,hV,hR,hI]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring







end
end DerivativeChainPrefixLaws



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws




theorem solution {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (u : ℂ) :
    (_root_.DerivativeChainPrefixLaws.centeredMomentMatrix w z u).det=
      ((∑ i,w i*‖z i-u‖^2)^2-‖∑ i,(w i:ℂ)*(z i-u)^2‖^2)/4 := by
  rw [_root_.DerivativeChainPrefixLaws.centeredMomentMatrix_complex_moments,Matrix.det_fin_two,Complex.sq_norm,Complex.normSq_apply]
  simp
  ring
