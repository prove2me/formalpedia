-- Prove2me | Theorems.hex_2d.hex_f8.Thm_CEPolytopeHard_Red_core_exp
-- name    : CEPolytopeHard.Red.core_exp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:26.925558+00:00
-- url     : https://prove2.me/theorems/2df8845e-abb9-5c0a-b5a5-e65f53df208d
-- title:
--   Theorem 4(i), reduction: circuits at constant tolerance reduce to $2^{-\mathrm{poly}(N)}$-correlated equilibria
-- statement:
--   For every rational tolerance $0<\tau<1/4$ there is a number of players $n_0$ such that for every real $C\ge1$ there is $k$ with a polynomial-time search reduction from
--   - satisfying every gate of a fan-out-two generalized circuit at tolerance $\tau$,
--
--   to
--   - computing a $2^{-(N^k+k)}$-correlated equilibrium supported on at most $N^C$ profiles in an $n_0$-player multilinear polytope game of encoding length $N$.
--
--   Composed with the PPAD-hardness of the circuit problem [71], this gives Theorem 4(i).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), Section 4.1, pp.19–25 (proof of Theorem 4(i))

import Mathlib
import Definitions.hex_a9.hex_f9.Def_CEPolytopeHard_gcircuitProblem
import Definitions.hex_4b.hex_62.Def_CEPolytopeHard_ceProblem
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **Proof of Theorem 4(i), the reduction** (Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang,
*The Complexity of Correlated Equilibria Beyond Normal-Form Games*, arXiv:2605.17665, Section 4.1,
pp.19–25: "By Claims 4.2 and 4.4, any such correlated equilibrium supported on at most 2^n points
yields a δ-fixed point of f … log(1/ζ) = O(r log b + log(r/δ)) = poly(n). As a result, m, log M,
and log(1/ϵ) are polynomial in n … For every fixed C, we have N^C ≤ 2^n").
For every rational tolerance `0 < τ < 1/4` there is a number of players `n₀` such that for every
`C ≥ 1` some `k` gives a polynomial-time search reduction from satisfying every gate of a
fan-out-two generalized circuit at tolerance `τ` to computing a `2^{−(N^k+k)}`-correlated
equilibrium with at most `N^C` support profiles in an `n₀`-player multilinear polytope game. -/
theorem core_exp (τ : ℚ) (h0 : 0 < τ) (h1 : τ < 1 / 4) :
    ∃ n₀ : ℕ, ∀ C : ℝ, 1 ≤ C → ∃ k : ℕ,
      CardinalMatching.SearchReduces (gcircuitProblem (τ : ℝ) 0)
        (ceProblem n₀ C (fun N => ((2 : ℝ) ^ (N ^ k + k))⁻¹)) := by sorry

end CEPolytopeHard.Red
