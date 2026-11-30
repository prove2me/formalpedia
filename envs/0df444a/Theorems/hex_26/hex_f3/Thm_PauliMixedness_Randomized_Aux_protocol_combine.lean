-- Prove2me | Theorems.hex_26.hex_f3.Thm_PauliMixedness_Randomized_Aux_protocol_combine
-- name    : PauliMixedness.Randomized.Aux.protocol_combine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:54:05.535139+00:00
-- url     : https://prove2.me/theorems/26f3be76-91ea-51fd-9a5a-3781c7e5d640
-- title:
--   Independent composition of nonadaptive Pauli protocols
-- statement:
--   Given $K$ nonadaptive Pauli protocols $A_1,\dots,A_K$ using $n_1,\dots,n_K$ copies and a post-processing function $F:\{0,1\}^K\to[0,1]$, there is a nonadaptive Pauli protocol $B$ using $\sum_rn_r$ copies (run each $A_r$ on its own fresh copies with an independent seed, then accept with probability $F$ of the $K$ decisions) such that for every state whose Pauli outcome masses sum to one,
--
--   $$\Pr_\rho[B\text{ accepts}]=\sum_{c\in\{0,1\}^K}\Big(\prod_{r}q_r^{c_r}(1-q_r)^{1-c_r}\Big)F(c),\qquad q_r=\Pr_\rho[A_r\text{ accepts}].$$
--
--   This formalizes the union-bound and amplification structure of Algorithm 1.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Near-Optimal Mixedness Testing with Pauli Measurements, STOC 2027 submission #231, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/231.pdf, Algorithm 1 p.15 and black-box amplification p.17

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol

namespace PauliMixedness.Randomized.Aux

/-- Running K nonadaptive protocols on disjoint fresh copies with independent seeds
and post-processing their K decisions by a [0,1]-valued function F is again a
nonadaptive Pauli protocol; its acceptance probability is the F-average over
independent Bernoulli decisions. -/
theorem protocol_combine {N K : ℕ} (n : Fin K → ℕ) (A : (r : Fin K) → PauliProtocol N (n r))
    (F : (Fin K → Bool) → Set.Icc (0 : ℝ) 1) :
    ∃ B : PauliProtocol N (∑ r, n r), ∀ ρ : Operator N,
      (∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) →
      acceptProbability B ρ = ∑ c : Fin K → Bool,
        (∏ r, if c r then acceptProbability (A r) ρ else 1 - acceptProbability (A r) ρ) *
          (F c : ℝ) := by sorry

end PauliMixedness.Randomized.Aux
