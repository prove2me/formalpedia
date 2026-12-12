-- Prove2me | Theorems.hex_23.hex_66.Thm_SmoothVDCP_corollary_4_18_shared
-- name    : SmoothVDCP.corollary_4_18_shared
-- status  : Open
-- author  : @agupte
-- created : 2026-12-12T22:34:57.193133+00:00
-- url     : https://prove2.me/theorems/2366e8fe-4946-5735-9a4a-55c0926a7494
-- title:
--   Corollary 4.18 — vector DCP over $B$-smooth moduli in time $n^{O(B^{1+o(1)}\log q)}B^{O(B^{2+o(1)}\log q)}$ (shared circuit layer)
-- statement:
--   This is the main result of the paper, stated on the platform's shared circuit layer.
--
--   There is a uniform family of $\{H,S,T,X,\mathrm{CNOT}\}$ circuits with sample access that solves the vector dihedral coset problem as follows. Let $n\ge1$, let $q>1$ be $B$-smooth (every prime factor of $q$ is at most $B$), and let $0<\varepsilon<1$. Given independent samples
--   $$\frac1{\sqrt2}\bigl(|0\rangle|\mathbf x\rangle+|1\rangle|\mathbf x+\mathbf s\rangle\bigr),\qquad \mathbf x\ \text{uniform in }\mathbb Z_q^n\text{ and unknown},$$
--   the algorithm recovers every secret $\mathbf s\in\mathbb Z_q^n$ with probability at least $1-\varepsilon$. Both its sample complexity and its running time are at most
--   $$n^{O(B^{1+o(1)}\log q)}\;B^{O(B^{2+o(1)}\log q)}\;\mathrm{poly}\!\left(\log\tfrac2\varepsilon\right).$$
--   For $B=\mathrm{polylog}(n)$ and $q=\mathrm{poly}(n)$ this is quasipolynomial in $n$.
--
--   **Formalization Note** The algorithm is a `SmoothVDCP_SampleFamily`, run at $(n,q,t)$ with $t=\lceil\log_2(1/\varepsilon)\rceil$. The family is chosen first; then for every $c>0$ there is $C>0$ such that for all $n,q,B,\varepsilon$ as above, sample count and size are at most
--   $$n^{C B^{1+c}\ln q}\;B^{C B^{2+c}\ln q}\;\bigl(\log_2(2/\varepsilon)\bigr)^{C},$$
--   the explicit form of the $O(\cdot)$ and $o(1)$ bounds. This restates `SmoothVDCP.corollary_4_18` on the shared instruction syntax, executor and encodings, so that existing results on that layer (uniform Clifford+T quantum Fourier transforms, compilation of reversible circuits, polynomial-time Turing-machine combinators) can be imported directly.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.5, Corollary 4.18 (= Informal Theorem 1.1, §1.1)

import Mathlib
import Definitions.hex_2a.hex_9d.Def_SmoothVDCP_SampleFamily

namespace SmoothVDCP

/-- **Corollary 4.18 (Vector DCP over smooth moduli)**, arXiv:2611.18857v1, §4.5
(= Informal Theorem 1.1), stated on the shared `QAlgorithms` circuit layer. There is one uniform
family of `{H, S, T, X, CNOT}` circuits with sample access such that for every `c > 0` there is
`C > 0` with the following property: for all `n ≥ 1`, `B`-smooth `q > 1` and `0 < ε < 1`, with
`t = ⌈log₂(1/ε)⌉`, the circuit at `(n, q, t)` outputs every secret `s ∈ ℤ_q^n` with probability at
least `1 - ε`, and both its number of samples and its size are at most
`n^{C B^{1+c} ln q} · B^{C B^{2+c} ln q} · (log₂(2/ε))^C`. -/
theorem corollary_4_18_shared :
    ∃ F : SampleFamily, F.Uniform ∧
      ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
        ∀ (n q B : ℕ) [NeZero q] (ε : ℝ), 1 ≤ n → 1 < q → IsSmooth B q → 0 < ε → ε < 1 →
          let t := ⌈Real.logb 2 (1 / ε)⌉₊
          let bound : ℝ := (n : ℝ) ^ (C * (B : ℝ) ^ (1 + c) * Real.log q) *
            (B : ℝ) ^ (C * (B : ℝ) ^ (2 + c) * Real.log q) * Real.logb 2 (2 / ε) ^ C
          (∀ s : Fin n → ZMod q, 1 - ε ≤ F.successProb n q t s) ∧
            (F.samples n q t : ℝ) ≤ bound ∧ (F.size n q t : ℝ) ≤ bound := by sorry

end SmoothVDCP
