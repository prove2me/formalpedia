-- Prove2me | Theorems.hex_28.hex_4c.Thm_EthierKurtz_IsStandardBrownian_indepFun_shift
-- name    : EthierKurtz.IsStandardBrownian.indepFun_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:19:29.651496+00:00
-- url     : https://prove2.me/theorems/284c5105-d305-59c8-a40f-e146f4afee41
-- title:
--   Weak Markov property: the increments of $d$-dimensional Brownian motion after $t_0$ are independent of its past
-- statement:
--   Let $W=(W_t)_{t\ge0}$ be a standard $d$-dimensional Brownian motion on a probability space $(\Omega,\mathcal F,P)$ (in the sense of `EthierKurtz.IsStandardBrownian`) and let $t_0\ge0$. Then the path-valued random variables
--
--   $$\big(W_{t_0+t}-W_{t_0}\big)_{t\ge0}\qquad\text{and}\qquad \big(W_t\big)_{0\le t\le t_0}$$
--
--   are independent (each path space carries the product $\sigma$-algebra).
--
--   This is the $d$-dimensional form of the weak Markov property of Brownian motion. It is used to compute conditional expectations of functionals of an Euler scheme given the past of its driving Brownian motion.
--
--   **Formalization Note.** The proof combines Mathlib's one-dimensional statement `ProbabilityTheory.IsPreBrownianReal.indepFun_shift` with the independence of the coordinates, through the product structure of their joint law.
-- source:
--   Weak Markov property of Brownian motion; d-dimensional version of Mathlib's ProbabilityTheory.IsPreBrownianReal.indepFun_shift. Used in Egéa–Panloup, arXiv:2109.07753v2, p. 24, proof of Lemma 3.2 ('we deduce from the Markov property').

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EthierKurtz

theorem IsStandardBrownian.indepFun_shift {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (t₀ : ℝ≥0) :
    IndepFun (fun ω t => W (t₀ + t) ω - W t₀ ω) (fun ω (t : Set.Iic t₀) => W t ω) P := by sorry

end EthierKurtz
