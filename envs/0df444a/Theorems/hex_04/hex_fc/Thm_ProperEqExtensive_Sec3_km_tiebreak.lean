-- Prove2me | Theorems.hex_04.hex_fc.Thm_ProperEqExtensive_Sec3_km_tiebreak
-- name    : ProperEqExtensive.Sec3.km_tiebreak
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:04:43.38666+00:00
-- url     : https://prove2.me/theorems/04fcec7d-19b6-57f6-b59d-361753b072a3
-- title:
--   KM best responses are not unique under ties (footnote 4)
-- statement:
--   The Kohlberg–Mertens (KM) best response is not unique when there are ties, so the promise in Theorem 3.2 is a genuine restriction.
--
--   Recall Theorem 3.2 of the source: for $u\in\mathbb R^d$, a KM best response on the hypercube is any vector
--
--   $$
--   x=\sum_{i=0}^{2^d-1}\epsilon^i s_i ,
--   $$
--
--   where $s_0\succeq s_1\succeq\cdots\succeq s_{2^d-1}$ lists the vertices of $\{0,1\}^d$ in descending order of utility $\langle u,s\rangle$ and $\epsilon$ is a formal symbol. Footnote 4 remarks that "there can be more than one such vector, due to tiebreaking".
--
--   **Claim.** Take $d=1$ and $u=0$, so the two vertices $1$ and $0$ of $\{0,1\}$ tie. Both orderings $(s_0,s_1)=(1,0)$ and $(s_0,s_1)=(0,1)$ are KM orderings, and their KM best responses are
--
--   $$
--   x=\epsilon^0\cdot 1+\epsilon^1\cdot 0=1\qquad\text{and}\qquad x'=\epsilon^0\cdot0+\epsilon^1\cdot 1=\epsilon .
--   $$
--
--   In particular, the powers of $\epsilon$ in the leading terms of $x[1]$ differ ($0$ versus $1$). So the promise in Theorem 3.2, that "this leading term is the same for all KM best responses", fails for this input.
--
--   **Formalization Note** A KM ordering is a bijection $e:\{0,\dots,2^d-1\}\to\{0,1\}^d$ with non-increasing utilities (`IsKMOrder`); coordinate $k$ of the KM best response is the integer polynomial `kmPoly e k` in the symbol $\epsilon$, and `kmLeadExp` is its lowest exponent with a nonzero coefficient (trailing degree).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3, p. 7 (PDF p. 10), Theorem 3.2 and footnote 4 ('there can be more than one such vector, due to tiebreaking').

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem km_tiebreak :
    ∃ e e' : Fin (2 ^ 1) → (Fin 1 → Bool),
      IsKMOrder (fun _ => (0 : ℝ)) e ∧ IsKMOrder (fun _ => (0 : ℝ)) e' ∧
      kmPoly e 0 = 1 ∧ kmPoly e' 0 = Polynomial.X ∧
      kmLeadExp e 0 = 0 ∧ kmLeadExp e' 0 = 1 := by
  sorry

end ProperEqExtensive.Sec3
