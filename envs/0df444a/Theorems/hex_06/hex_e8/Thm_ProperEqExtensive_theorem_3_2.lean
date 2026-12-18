-- Prove2me | Theorems.hex_06.hex_e8.Thm_ProperEqExtensive_theorem_3_2
-- name    : ProperEqExtensive.theorem_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:58.410479+00:00
-- url     : https://prove2.me/theorems/06e864a1-4830-5b59-8acf-21d1e6be50e1
-- title:
--   Theorem 3.2 — computing the leading ε-exponent of the KM symbolic best response on the hypercube is #P-hard under Turing reductions
-- statement:
--   Given a rational utility vector $u$, let a KM best response on the hypercube be $x=\sum_{i=0}^{2^d-1}\varepsilon^is_i$ where $s_0\succeq\dots\succeq s_{2^d-1}$ lists the vertices of $\{0,1\}^d$ in descending order of utility and $\varepsilon$ is a formal symbol. The promise problem "given $u$, compute the power of $\varepsilon$ in the leading term of $x^*[1]$, promised that this leading term is the same for all KM best responses $x^*$" is #P-hard under polynomial-time Turing reductions.
--
--   Differences from the source:
--   - reading: x ∈ [0,1]^d of the form Σ ε^i s_i with ε symbolic; "leading term" → x is a vector of formal polynomials in ℤ[ε]; the leading term is the lowest-degree term (natTrailingDegree), the dominant one as ε → 0; reason: the unnormalised sum is not in [0,1]^d for numeric ε; the proof identifies the leading term of x*[1] as ε^k with k the first index whose vertex has s[1] = 1; normalizing by Σ ε^i would not change it
--   - encoding: u ∈ ℝ^d → u ∈ ℚ^{d+1} written in binary (at least one coordinate, so x*[1] exists); reason: inputs are finite strings; the reduction uses rational u = (−(W + 1/2), −w)
--   - reading: #P-hard under Turing reductions → every oracle answering correctly on all promise instances Turing-computes every #P function in polynomial time (adaptive queries, polynomial transcript); reason: standard definition; the oracle is unconstrained off the promise
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Theorem 3.2, p. 8 (PDF 10)

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive

/-- arXiv:2602.10096v1, Theorem 3.2, p. 8 (PDF 10): given a (rational) utility vector `u`,
computing the power of `ε` in the leading term of the first coordinate `x*[1]` of the
Kohlberg–Mertens symbolic best response `x* = ∑_{i=0}^{2^d−1} ε^i s_i` on the hypercube
(`s_0 ⪰ ⋯ ⪰ s_{2^d−1}` the vertices of `{0,1}^d` sorted by utility, `ε` a formal symbol), under the
promise that this leading term is the same for all KM best responses, is #P-hard under
polynomial-time Turing reductions. -/
theorem theorem_3_2 : SharpPHardTuring kmValid kmCorrect := by sorry

end ProperEqExtensive
