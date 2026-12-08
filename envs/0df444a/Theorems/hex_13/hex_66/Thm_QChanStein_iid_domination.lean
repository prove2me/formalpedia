-- Prove2me | Theorems.hex_13.hex_66.Thm_QChanStein_iid_domination
-- name    : QChanStein.iid_domination
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:58.581487+00:00
-- url     : https://prove2.me/theorems/13660a7b-d9af-5bef-9b31-1bde85173ae4
-- title:
--   IID domination (4.8): $N_n\le\lambda M_n+g_n\Delta_n(\lambda)Q_{n,\lambda}$ with $Q_{n,\lambda}$ a mixture of IID channel Choi powers (Section 4, p. 10)
-- statement:
--   Let $\mathcal N,\mathcal M:A\to B$ be CPTP. For every $n\ge1$ and $\lambda>0$ there is a mixture $Q_{n,\lambda}=\int(J^{\mathcal C})^{\otimes n}\,d\mu_{n,\lambda}(\mathcal C)$ of IID channel Choi powers, i.e. an element of $K_{\mathrm{iid},n}=\operatorname{conv}\{(J^{\mathcal C})^{\otimes n}:\mathcal C\text{ CPTP}\}$, such that
--   $$N_n\le\lambda M_n+g_n\Delta_n(\lambda)\,Q_{n,\lambda}\qquad(4.8),$$
--   with $g_n=\binom{n+d_A^2d_B^2-1}{n}$.
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: Q_{n,λ} = ∫ (J^C)^{⊗n} dμ_{n,λ}(C) → Q ∈ Kiid a b n = conv{(J^C)^{⊗n} : C CPTP} (finite convex combinations); reason: the barycenter of a probability measure on the compact set {(J^C)^{⊗n}} lies in its convex hull, which is closed in finite dimensions; the paper itself uses Q_{n,e^{nt}} ∈ K_iid,n (p. 15)
--   - encoding: n-slot testers with n a positive integer → hypothesis 1 ≤ n; reason: the paper's slot number n is a positive integer
-- source:
--   arXiv:2609.30268v1, IID domination (4.8) (Section 4, p. 10), p. 10

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- IID domination (4.8) (arXiv:2609.30268v1, Section 4, p. 10): for every `n ≥ 1` and `λ > 0`
there is a mixture `Q_{n,λ}` of IID channel Choi powers `(J^C)^{⊗n}` (an element of `K_{iid,n}`)
with `N_n ≤ λM_n + g_n Δ_n(λ) Q_{n,λ}`. -/
theorem iid_domination {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (n : ℕ) (hn : 1 ≤ n) (l : ℝ) (hl : 0 < l) :
    ∃ Q ∈ Kiid a b n,
      (l • choiPow M n + ((gFactor a b n : ℝ) * Delta n l N M) • Q - choiPow N n).PosSemidef := by sorry

end QChanStein
