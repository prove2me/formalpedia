-- Prove2me | Theorems.hex_37.hex_5b.Thm_QChanStein_theorem_3_1
-- name    : QChanStein.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:15.428039+00:00
-- url     : https://prove2.me/theorems/375ba35e-7399-5c97-bf36-73d8e642fbf1
-- title:
--   Theorem 3.1 — exact one-shot duality of $D^{1-q,\mathrm{par}}_H$ and $D^{1-q,\mathrm{gen}}_H$ with the modified smooth max-relative entropies (all, aff)
-- statement:
--   **Theorem 3.1 (Exact one-shot duality).** Let $\mathcal N,\mathcal M:A\to B$ be finite-dimensional CPTP maps satisfying $\operatorname{supp}J^{\mathcal N}\subseteq\operatorname{supp}J^{\mathcal M}$. For every $n\ge1$ and $q\in(0,1)$,
--   $$D^{1-q,\mathrm{par}}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=\inf_{0\le\delta<q}\Big\{\widetilde D^\delta_{\max,\mathrm{all}}(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})-\log(q-\delta)\Big\}\qquad(3.6),$$
--   $$D^{1-q,\mathrm{gen}}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=\inf_{0\le\delta<q}\Big\{\widetilde D^\delta_{\max,\mathrm{aff}}(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})-\log(q-\delta)\Big\}\qquad(3.7).$$
--   Here $q$ is the required null acceptance and $\delta$ the smoothing budget; the endpoint $\delta=0$ is included.
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: supp J^N ⊆ supp J^M → SuppLE (choi N) (choi M), i.e. ker J^M ⊆ ker J^N; reason: equivalent for positive semidefinite J^N, J^M
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
-- source:
--   arXiv:2609.30268v1, Theorem 3.1, p. 7

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Theorem 3.1 (Exact one-shot duality), arXiv:2609.30268v1, p. 7. For CPTP `N, M` with
`supp J^N ⊆ supp J^M`, every `n ≥ 1` and `q ∈ (0,1)`:
`D^{1−q,par}_H(N^{⊗n}‖M^{⊗n}) = inf_{0≤δ<q} {D̃^δ_{max,all}(N^{⊗n}‖M^{⊗n}) − log(q − δ)}` (3.6) and
`D^{1−q,gen}_H(N^{⊗n}‖M^{⊗n}) = inf_{0≤δ<q} {D̃^δ_{max,aff}(N^{⊗n}‖M^{⊗n}) − log(q − δ)}` (3.7). -/
theorem theorem_3_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (hsupp : SuppLE (choi N) (choi M)) (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    DH .par (1 - q) n N M =
      (⨅ (δ : ℝ) (_ : 0 ≤ δ ∧ δ < q),
        (modSmoothDmax .all δ n N M - ((Real.log (q - δ) : ℝ) : EReal))) ∧
    DH .gen (1 - q) n N M =
      (⨅ (δ : ℝ) (_ : 0 ≤ δ ∧ δ < q),
        (modSmoothDmax .aff δ n N M - ((Real.log (q - δ) : ℝ) : EReal))) := by sorry

end QChanStein
