-- Prove2me | Theorems.hex_00.hex_9c.Thm_QChanStein_finite_use_converse
-- name    : QChanStein.finite_use_converse
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:10.597809+00:00
-- url     : https://prove2.me/theorems/009cc3de-54c5-5c8b-95c6-c0075e7b7f1f
-- title:
--   Finite-use converse (6.1)-(6.3) for general testers: $a^pb^{1-p}/g_n\le e^{n(p-1)\widetilde D^\infty_p}$, the $D_H$ bound and the decay bound (Section 6.1, p. 16)
-- statement:
--   Let $\mathcal N,\mathcal M:A\to B$ be CPTP with $\operatorname{supp}J^{\mathcal N}\subseteq\operatorname{supp}J^{\mathcal M}$ (standing assumption to the end of Section 6), $n\ge1$, $p>1$. Every general $n$-slot tester with acceptance pair $(a,b)$ satisfies
--   $$\frac{a^pb^{1-p}}{g_n}\le\exp\big[(p-1)\widetilde D_p(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})\big]\le e^{n(p-1)\widetilde D^\infty_p(\mathcal N\|\mathcal M)}\qquad(6.1),$$
--   the binary moment being $0$ at $(a,b)=(0,0)$ ($b=0$ implies $a=0$). In particular, for $0\le\varepsilon<1$ ($a\ge1-\varepsilon$),
--   $$D^{\varepsilon,\mathrm{gen}}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})\le n\widetilde D^\infty_p(\mathcal N\|\mathcal M)+\frac{\log g_n+p\log(1/(1-\varepsilon))}{p-1}\qquad(6.2),$$
--   and for every $r$, $b\le e^{-nr}$ implies
--   $$a\le g_n^{1/p}\exp\Big[-n\frac{p-1}{p}\big(r-\widetilde D^\infty_p(\mathcal N\|\mathcal M)\big)\Big]\qquad(6.3).$$
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: supp J^N ⊆ supp J^M → SuppLE (choi N) (choi M), i.e. ker J^M ⊆ ker J^N; reason: equivalent for positive semidefinite J^N, J^M
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: a^p b^{1−p}/g_n ≤ exp[(p−1)D̃_p(N^{⊗n}‖M^{⊗n})], binary moment 0 at (a,b) = (0,0) (6.1) → a^p ≤ g_n · exp[(p−1)D̃_p(N^{⊗n}‖M^{⊗n})] · b^{p−1} in [0, ∞]; reason: equivalent for b > 0; for b = 0 it says a = 0, as the page states
--   - reading: 'a ≥ 1 − ε implies D^{ε,gen}_H ≤ …' (6.2) → the bound on D^{ε,gen}_H for every ε with 0 ≤ ε < 1; reason: D^{ε,gen}_H is the optimum over exactly the general testers with a ≥ 1 − ε; ε ranges over the domain 0 ≤ ε < 1 of Definition 2.3
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, Finite-use converse (6.1)-(6.3) (Section 6.1, p. 16), p. 16

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Finite-use converse (6.1)-(6.3) (arXiv:2609.30268v1, Section 6.1, p. 16). Under Choi support
inclusion, for `n ≥ 1`, `p > 1` and `K = exp[(p−1) D̃_p(N^{⊗n}‖M^{⊗n})]`: every general tester with
acceptance pair `(a, b)` has `a^p b^{1−p} / g_n ≤ K` (multiplied out, `a^p ≤ g_n K b^{p−1}`, which
is the page's convention at `(a, b) = (0, 0)` and says `a = 0` when `b = 0`), and
`K ≤ e^{n(p−1) D̃^∞_p(N‖M)}` (6.1); for `ε ∈ [0,1)`,
`D^{ε,gen}_H(N^{⊗n}‖M^{⊗n}) ≤ n D̃^∞_p(N‖M) + (log g_n + p log(1/(1−ε)))/(p−1)` (6.2); and
`b ≤ e^{−nr}` implies `a ≤ g_n^{1/p} exp[−n ((p−1)/p)(r − D̃^∞_p(N‖M))]` (6.3). -/
theorem finite_use_converse {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp : 1 < p) :
    (∀ T ∈ genTesters a b n,
      ENNReal.ofReal (accProb N n T.1 ^ p) ≤
        (gFactor a b n : ENNReal) *
          EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) *
            ENNReal.ofReal (accProb M n T.1 ^ (p - 1))) ∧
    EReal.exp (((p - 1 : ℝ) : EReal) * stabDiv p (tensorPow N n) (tensorPow M n)) ≤
      EReal.exp ((((n : ℝ) * (p - 1) : ℝ) : EReal) * regDiv p N M) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      DH .gen ε n N M ≤ ((n : ℝ) : EReal) * regDiv p N M +
        (((Real.log (gFactor a b n) + p * Real.log (1 / (1 - ε))) / (p - 1) : ℝ) : EReal)) ∧
    (∀ r : ℝ, ∀ T ∈ genTesters a b n, accProb M n T.1 ≤ Real.exp (-((n : ℝ) * r)) →
      ENNReal.ofReal (accProb N n T.1) ≤
        ENNReal.ofReal ((gFactor a b n : ℝ) ^ (1 / p)) *
          EReal.exp (-((((n : ℝ) * (p - 1) / p : ℝ) : EReal) * ((r : EReal) - regDiv p N M)))) := by sorry

end QChanStein
