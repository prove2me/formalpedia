-- Prove2me | solution 1 for DerivativeChainContinuation.sixth11_branch_correction_bounds
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:29:59.46963+00:00
-- url     : https://prove2.me/submissions/66396fec-c2df-4d0a-9488-7cc708be18e0

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
import Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_6f.hex_77.Thm_DerivativeChainContinuation_certified_polynomial_graph
import Theorems.hex_b4.hex_f4.Thm_DerivativeChainContinuation_certified_polynomial_signed_bounds
import Theorems.hex_60.hex_df.Thm_DerivativeChainContinuation_sixth11_polynomial_error_budgets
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
namespace DerivativeChainContinuation
theorem sixth11_inverse_norm (z : ℂ) (hx : 0<z.re) (hX : 4/5≤z.re^2) : ‖z⁻¹‖^2≤5/4 := by
  rw [norm_inv,inv_pow,Complex.sq_norm,Complex.normSq_apply]
  apply (inv_le_comm₀ (by nlinarith [sq_nonneg z.im]) (by norm_num)).mpr
  norm_num
  nlinarith [sq_nonneg z.im]






end DerivativeChainContinuation


set_option autoImplicit false
namespace DerivativeChainContinuation








theorem sixth11_centres_are_polynomials (i : Fin 3) (t : ℂ) :
    realPowerPolynomial (sixth11InverseCoefficients i) t=sixth11InverseCentres i t := by
  fin_cases i <;> rfl
end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation






 theorem sixth11_branch_certificate (i : Fin 3) :
    (∀ t,sixth11InverseBranches i t=(sixth11Alpha i:ℂ)-(sixth11Slope i:ℂ)*t+
      t^2*(realPowerPolynomial (fun k : Fin 23 => sixth11InverseCoefficients i k.succ.succ) t+
        certifiedGraphTail (sixth11InverseBranches i) (realPowerPolynomial (sixth11InverseCoefficients i)) t)) ∧
    |sixth11Alpha i-sixth11InverseCoefficients i 0|≤1/100000000 ∧
    |sixth11Slope i+sixth11InverseCoefficients i 1|≤1/100000000 ∧
    DifferentiableOn ℂ (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i))) (Metric.ball 0 2) ∧
    (∀ t : ℂ,‖t‖<2 → ‖certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) t‖≤1/100000000) ∧
    (∀ x : ℝ,|x|<2 → (certifiedGraphTail (sixth11InverseBranches i)
      (realPowerPolynomial (sixth11InverseCoefficients i)) (x:ℂ)).im=0) := by
  have hf:=Classical.choose_spec sixth11_complete_validated_inverse
  apply certified_polynomial_graph 23 (sixth11InverseCoefficients i) (sixth11InverseBranches i)
    (1/100000000) (hf.2.1 i)
  · intro t ht
    rw [sixth11_centres_are_polynomials]
    exact (hf.1 i t ht.le).1
  · intro x hx
    exact hf.2.2.1 i x hx.le






end DerivativeChainContinuation


set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators



theorem sixth11_absolute_correction_budgets (i : Fin 3) :
    |sixth11InverseCoefficients i 2|+sixth11PolynomialDelta i+28*(1/100000000)≤
      sixth11CorrectionBudget i*(4/5) := by
  fin_cases i
  · change |(300744992746169667542884372827615945/10633823966279326983230456482242756608:ℝ)|+(3/500)+28*(1/100000000)≤(11/250)*(4/5)
    norm_num
  · change |(31521055134805283342866334619312171969/340282366920938463463374607431768211456:ℝ)|+(51/1000)+28*(1/100000000)≤(181/1000)*(4/5)
    norm_num
  · change |(27279760396915615072417736895194463631/170141183460469231731687303715884105728:ℝ)|+(97/1000)+28*(1/100000000)≤(323/1000)*(4/5)
    norm_num






end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

 theorem scalar_inverse_intervals_absolute (γ D U K A B : ℝ) (hU : 0<U)
    (hN : |γ|+D≤K*U)
    (h : (γ-D)/U≤A ∧ A≤(γ+D)/U ∧ -(γ+D)/U≤B ∧ B≤-(γ-D)/U) :
    |A|≤K ∧ |B|≤K := by
  have hγlo:=neg_le_abs γ
  have hγhi:=le_abs_self γ
  have hAlo : -K≤(γ-D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hAhi : (γ+D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  have hBlo : -K≤ -(γ+D)/U := by apply (le_div_iff₀ hU).mpr; linarith
  have hBhi : -(γ-D)/U≤K := by apply (div_le_iff₀ hU).mpr; linarith
  exact ⟨abs_le.mpr ⟨hAlo.trans h.1,h.2.1.trans hAhi⟩,
    abs_le.mpr ⟨hBlo.trans h.2.2.1,h.2.2.2.trans hBhi⟩⟩








end DerivativeChainContinuation

theorem solution (i : Fin 3) (z : ℂ)
    (hx : 0<z.re) (hy : 0<z.im) (hX : 4/5≤z.re^2) :
    |(sixth11Remainder i z).re/z.re|≤ sixth11CorrectionBudget i ∧
      |(sixth11Remainder i z).im/z.im|≤ sixth11CorrectionBudget i := by
  have hc:=sixth11_branch_certificate i
  have hh:=certified_polynomial_signed_bounds 22 (sixth11InverseCoefficients i)
    (sixth11InverseBranches i) (1/100000000) (sixth11PolynomialDelta i)
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 (sixth11_polynomial_error_budgets i)
    z hx hy (by linarith [sixth11_inverse_norm z hx hX])
  have hK : 0≤ sixth11CorrectionBudget i := by fin_cases i <;> norm_num [sixth11CorrectionBudget]
  have hU : 4/5≤z.re^2+z.im^2 := by nlinarith [sq_nonneg z.im]
  have hN:=sixth11_absolute_correction_budgets i
  have hKU:=mul_le_mul_of_nonneg_left hU hK
  apply scalar_inverse_intervals_absolute (sixth11InverseCoefficients i 2)
    (sixth11PolynomialDelta i+28*(1/100000000)) (z.re^2+z.im^2) (sixth11CorrectionBudget i)
    ((sixth11Remainder i z).re/z.re) ((sixth11Remainder i z).im/z.im)
    (by linarith) (by linarith) hh
