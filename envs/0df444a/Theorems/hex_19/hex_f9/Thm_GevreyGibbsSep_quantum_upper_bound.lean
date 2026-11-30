-- Prove2me | Theorems.hex_19.hex_f9.Thm_GevreyGibbsSep_quantum_upper_bound
-- name    : GevreyGibbsSep.quantum_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:14:36.43813+00:00
-- url     : https://prove2.me/theorems/19f98049-415c-589a-aa11-efaaba0d0bed
-- title:
--   Quantum upper bound (8) at $\xi=\tfrac12$ in the regime $\rho d=O(1)$
-- statement:
--   This is the quantum half of Theorem 1 (the first-order quantum upper bound, Theorem 2 / Eq. (8)), specialised to $\xi = \tfrac12$ and to the radius regime of the separation theorem.
--
--   Let $s>1$ and $c_1>0$. There are constants $C_q>0$ and $m_q\in\mathbb N$, depending only on $s$ and $c_1$, such that the following holds for every dimension $d\ge 1$, every barrier amplitude $\alpha\ge 1$, every radius $\rho>0$ with $\rho\, d\le c_1$ and every accuracy $0<\varepsilon<\tfrac12$. There is a first-order quantum algorithm family $\beta\mapsto A_\beta$ (fixed before the instance; it receives the inverse temperature $\beta$ as input and accesses $E$ only through the coherent gradient oracle $O_{\nabla E}$ and its inverse) with $T$ oracle calls such that
--
--   1. for every $\beta>0$ and every potential $E$ whose scaled potential $\beta E$ belongs to the class $\mathscr W^s(\alpha,\tfrac12,\rho)$, the output law $\eta$ of $A_\beta$ run with the oracle of $E$ satisfies $\mathrm{TV}(\eta, p)\le\varepsilon$, where $p\propto e^{-\beta E}$ is the Gibbs state on $\mathbb T^d$;
--   2. the query count obeys
--   $$T\le C_q\,\sqrt{\alpha d}\Big(1+\frac{d+\tfrac12}{\rho}\Big[ds+\log\frac{\alpha(1+\tfrac{1}{2\rho})}{\varepsilon}\Big]^s\Big)\log^2\frac1\varepsilon\cdot\log^{m_q}\frac{\alpha d}{\varepsilon},$$
--   i.e. $T\le C_q\,F_8\,\log^{m_q}(\alpha d/\varepsilon)$ with $F_8$ the expression inside $\widetilde O(\cdot)$ in Eq. (8).
--
--   This is the quantum hypothesis used in the proof of Theorem 1 (Section V.B): in the separation regime $1/\rho=\Theta(d^{1+s}\alpha^{1/d}\log^s\alpha)$ one has $\rho d=O(1)$.
--
--   **Formalization Note** The quantum model is the mission's reading (`FirstOrderQAlg`, `qOutputLaw`): exact-real registers $\ell^2(\mathbb R^d\times\mathbb R^d\times W)$, instance-independent unitaries interleaved with $T$ calls to $(x,b,w)\mapsto(x,b+\nabla E(x),w)$ or its inverse, a final basis measurement and classical post-processing. The regime hypothesis $\rho d\le c_1$ replaces the window of Theorem 1; $\widetilde O$ is read as $C_q\,F_8\log^{m_q}(\alpha d/\varepsilon)$ as in the main theorem.
-- source:
--   Olivucci et al., Provable Quantum–Classical Separation for Continuous Gibbs Sampling, arXiv:2608.24527 (STOC 2027 #68), Theorem 2 (= Theorem A.5, Eq. (A89)) and Eq. (8), p.6 and p.10; used in the proof of Theorem 1, Section V.B, p.16

import Mathlib
import Definitions.hex_15.hex_cb.Def_GevreyGibbsSep_gibbs
import Definitions.hex_76.hex_06.Def_GevreyGibbsSep_tv
import Definitions.hex_62.hex_d7.Def_GevreyGibbsSep_GibbsClass
import Definitions.hex_9c.hex_1c.Def_GevreyGibbsSep_FirstOrderQAlg
import Definitions.hex_18.hex_f9.Def_GevreyGibbsSep_qOutputLaw
import Definitions.hex_d9.hex_19.Def_GevreyGibbsSep_F8

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace GevreyGibbsSep

theorem quantum_upper_bound :
    ∀ s : ℝ, 1 < s → ∀ c₁ : ℝ, 0 < c₁ →
    ∃ Cq : ℝ, ∃ mq : ℕ, 0 < Cq ∧
    ∀ d : ℕ, 0 < d → ∀ α : ℝ, 1 ≤ α → ∀ ρ : ℝ, 0 < ρ → ρ * d ≤ c₁ →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ (W : Type) (T : ℕ) (A : ℝ → FirstOrderQAlg d W T),
        (∀ β : ℝ, 0 < β → ∀ E : (Fin d → ℝ) → ℝ,
            (fun x => β * E x) ∈ GibbsClass d s α (1 / 2) ρ →
            tv (qOutputLaw (A β) E) (gibbs (fun x => β * E x)) ≤ ε) ∧
        (T : ℝ) ≤ Cq * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ mq := by sorry

end GevreyGibbsSep
