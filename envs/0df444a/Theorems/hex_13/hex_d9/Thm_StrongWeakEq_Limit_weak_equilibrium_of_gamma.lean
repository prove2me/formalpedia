-- Prove2me | Theorems.hex_13.hex_d9.Thm_StrongWeakEq_Limit_weak_equilibrium_of_gamma
-- name    : StrongWeakEq.Limit.weak_equilibrium_of_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:43.215559+00:00
-- url     : https://prove2.me/theorems/13d90b51-5e17-58e7-9d39-a825f97114ac
-- title:
--   Proof of Theorem 5.2, p. 18 — under (2.3) and (5.8), (3.10) implies that $Q^*$ is a weak equilibrium
-- statement:
--   This is the last step of the proof of Theorem 5.2: the passage from the first-order condition (3.10) to the weak-equilibrium property (2.7), under the decay assumption (5.8) in place of condition (3.3) of Theorem 3.1.
--
--   Let $S=\{1,\dots,N\}$, let $D_i\subseteq E_i$ be the admissible generator rows at state $i$, and let $\mathcal Q=\{Q: Q_i\in D_i\ \forall i\}$. Let the payoff $f(t,i,q)$ satisfy the standing assumptions (2.1)–(2.3): $t\mapsto f(t,i,q)$ is continuous on $[0,\infty)$ for $q\in D_i$, and for each $c>0$ the function $t\mapsto\sup_{i,\,q\in D_i,\,\|q\|\le c}|f(t,i,q)|$ has an integrable majorant on $[0,\infty)$. Assume also (5.8): there is $T>0$ such that $t\mapsto|f(t,i,q)|$ is nonincreasing on $[T,\infty)$ for all $i$ and $q\in D_i$. Write
--   $$F(i,Q)=\int_0^\infty\sum_j (e^{tQ})_{ij}\,f(t,j,Q_j)\,dt,\qquad \Gamma^{Q^*}(q)=f(0,i,q)+q\cdot F(Q^*).$$
--
--   If $Q^*\in\mathcal Q$ satisfies (3.10),
--   $$\Gamma^{Q^*}(Q^*_i)\ \ge\ \Gamma^{Q^*}(Q_i)\qquad\text{for all }(i,Q)\in S\times\mathcal Q,$$
--   then $Q^*$ is a weak equilibrium: for every $i\in S$ and $Q\in\mathcal Q$,
--   $$\liminf_{\varepsilon\downarrow0}\frac{F(i,Q^*)-F(i,Q\otimes_\varepsilon Q^*)}{\varepsilon}\ \ge\ 0 .$$
--
--   The paper derives the weak-equilibrium property of the limit point in Theorem 5.2 from (3.10) through Theorem 3.1, whose hypothesis (3.3) is not among the assumptions of Theorem 5.2. This lemma supplies that step under the assumptions that Theorem 5.2 does make: the expansion (3.2) of Lemma 3.1 holds under (2.2)–(2.3), and (5.8) gives the convergence of the shifted payoffs $F_\varepsilon(Q^*)\to F(Q^*)$ as $\varepsilon\downarrow0$ needed to identify the first-order term.
--
--   **Formalization Note** The liminf condition is encoded as in `IsWeakEquilibrium`: for every $\eta>0$, eventually as $\varepsilon\downarrow0$ the difference quotient is at least $-\eta$.
-- source:
--   Y.-J. Huang and Z. Zhou, Strong and Weak Equilibria for Time-Inconsistent Stochastic Control in Continuous Time, arXiv:1809.09243v3, https://arxiv.org/abs/1809.09243 — proof of Theorem 5.2 (p. 18, last sentence: (3.10) and Theorem 3.1), using Lemma 3.1 (3.2) (p. 6) and the argument of Theorem 3.1 (p. 7), with (5.8) (p. 17) replacing (3.3)

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_cd.hex_36.Def_StrongWeakEq_Limit_Discretization

namespace StrongWeakEq.Limit

/-- Last step of the proof of Theorem 5.2, p. 18 (via Lemma 3.1 (3.2), p. 6, and the proof of
Theorem 3.1, p. 7, with (5.8) in place of (3.3)): under (2.1)–(2.3) and (5.8), a control
`Q* ∈ 𝒬` satisfying (3.10), `Γ^{Q*}(Q*ᵢ) ≥ Γ^{Q*}(Qᵢ)` for all `(i, Q) ∈ S × 𝒬`, is a weak
equilibrium. -/
theorem weak_equilibrium_of_gamma {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : StrongWeakEq.Existence.Standing D f)
    (h58 : EventuallyNonincreasing D f)
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ StrongWeakEq.Existence.Controls D)
    (hΓ : ∀ i, ∀ Q ∈ StrongWeakEq.Existence.Controls D,
      StrongWeakEq.Existence.Gamma f Qs i (Q i) ≤ StrongWeakEq.Existence.Gamma f Qs i (Qs i)) :
    StrongWeakEq.Existence.IsWeakEquilibrium D f Qs := by sorry

end StrongWeakEq.Limit
