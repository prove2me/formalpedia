-- Prove2me | Theorems.hex_3f.hex_77.Thm_DiazModulus_finite_setOf_hankel_ker_finrank_lt_along_line
-- name    : DiazModulus.finite_setOf_hankel_ker_finrank_lt_along_line
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:10.248164+00:00
-- url     : https://prove2.me/theorems/3f775f35-0021-5caa-9ab5-87288e811ba0
-- title:
--   The Hankel rank is lower semicontinuous along a line: the Hankel kernel of ψ₀ + tψ on P_m is larger than that of ψ₀ for only finitely many t
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. Let $k$ be a field, $m \ge 0$ and $\psi_0, \psi$ $k$-linear forms on $k[X]$. Then the set of $t \in k$ for which the Hankel kernel of $\psi_0 + t\psi$ on $P_m$ has larger dimension than the Hankel kernel of $\psi_0$ is finite.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (the forms of maximal rank are dense): a minor argument along a line. Standard. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Lower semicontinuity of the Hankel rank along a line: `rank B_{ψ₀ + tψ} < rank B_{ψ₀}` for
only finitely many `t`. -/
theorem finite_setOf_hankel_ker_finrank_lt_along_line {k : Type*} [Field k] (m : ℕ) (ψ₀ ψ : k[X] →ₗ[k] k) :
    Set.Finite {t : k | Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) <
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀ + t • ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))))} := by
  sorry

end DiazModulus
