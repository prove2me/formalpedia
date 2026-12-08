-- Prove2me | Theorems.hex_31.hex_d1.Thm_Prove2MeBetaPrimeConvolution_self_convolution
-- name    : Prove2MeBetaPrimeConvolution.self_convolution
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:58.288686+00:00
-- url     : https://prove2.me/theorems/31d1b5f8-7ec7-5032-8535-52ad763a1026
-- title:
--   The full distributional identity
-- statement:
--   For every a > 0 and 0 < b < 1/2, the sum of two independent beta-prime(a,b) variables equals in law the product of a beta-prime(2a,b) variable and one plus the square root of the quotient of a beta(a,1/2) variable by a beta(b,1/2−b) variable. The three variables on the product side are independent. [Original source](https://arxiv.org/pdf/2108.09244v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/ferreira-simon-beta-prime/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/ferreira-simon-beta-prime/ROOT_REVIEW.md)
-- source:
--   Rui A. C. Ferreira and Thomas Simon, Convolution of beta prime distribution, Conjecture 1, arXiv:2108.09244v2, https://arxiv.org/pdf/2108.09244v2

import Definitions.hex_87.hex_cf.Def_Prove2MeBetaPrimeConvolution

open Prove2MeBetaPrimeConvolution

open scoped BigOperators

theorem Prove2MeBetaPrimeConvolution.self_convolution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1/2) :
    MeasureTheory.Measure.map (fun x : ℝ × ℝ => x.1 + x.2)
      ((betaPrime a b).prod (betaPrime a b)) =
    MeasureTheory.Measure.map (fun x : ℝ × (ℝ × ℝ) => x.1 * (1 + Real.sqrt (x.2.1/x.2.2)))
      ((betaPrime (2*a) b).prod ((beta a (1/2)).prod (beta b (1/2-b)))) := by sorry
