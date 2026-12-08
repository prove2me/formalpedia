-- Prove2me | Theorems.hex_2f.hex_50.Thm_CityLWEForms_prob_invertible
-- name    : CityLWEForms.prob_invertible
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:41.340351+00:00
-- url     : https://prove2.me/theorems/2f50a8ad-489e-5b18-9563-a2c64159955a
-- title:
--   Probability that a uniform $n\times n$ matrix over $\mathbb{Z}_q$ is invertible, $q$ prime
-- statement:
--   Let $q$ be a prime and $n\ge0$. Write $\mathsf{pInv}(q,n)$ for the probability that a uniform matrix $A\in\mathbb Z_q^{n\times n}$ is invertible (its determinant is a unit). Then
--
--   $$
--   \mathsf{pInv}(q,n)=\prod_{i=1}^{n}\Bigl(1-\frac1{q^{i}}\Bigr)\qquad\text{and}\qquad \mathsf{pInv}(q,n)\ge 1-\frac1{q-1}.
--   $$
--
--   Together with the normal-form identity this bounds the loss of the normal-form reduction by a constant factor for every prime $q\ge3$. For $q=2$ the lower bound is $0$.
--
--   **Formalization Note** The product is indexed by $i\in\{0,\dots,n-1\}$ with factors $1-1/q^{i+1}$, over the reals.
-- source:
--   Standard count of $GL_n(\mathbb F_q)$; cf. B. Applebaum, D. Cash, C. Peikert, A. Sahai, Fast cryptographic primitives and circular-secure encryption based on hard learning problems, CRYPTO 2009, https://doi.org/10.1007/978-3-642-03356-8_35 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

open Matrix

namespace CityLWEForms

/-- Invertibility of the first block (cf. ACPS09). For prime `q`, a uniform
`n × n` matrix over `Z_q` is invertible with probability `∏_{i=1}^{n} (1 - q^{-i})`, which is
at least `1 - 1/(q - 1)`. -/
theorem prob_invertible (q n : ℕ) [NeZero q] [Fact q.Prime] :
    pInv q n = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (i.val + 1)) ∧
      1 - 1 / ((q : ℝ) - 1) ≤ pInv q n := by sorry

end CityLWEForms
