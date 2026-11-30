-- Prove2me | Theorems.hex_28.hex_79.Thm_CEPolytopeHard_Red_poly_inst
-- name    : CEPolytopeHard.Red.poly_inst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:54.233339+00:00
-- url     : https://prove2.me/theorems/2879042b-c3eb-5827-a0ff-2989d9ab45a2
-- title:
--   The instance map of Theorem 4 is polynomial-time computable
-- statement:
--   For positive rational constants $\tau,\delta_c$ and a fixed exponent $e$, the map `instMapCore` which, on an input $1^a0s$, outputs the binary code of the game built from the circuit coded by $s$ with $\lceil128(L+1)^2/\delta^2\rceil(1+a)$ layers, $\delta=\delta_c/\max(d,1)^e$, and the parameters of (12) and (18), is computable in polynomial time by a one-tape Turing machine.
--
--   All parameters have polynomially many bits: $b$ and $\lceil128(L+1)^2/\delta^2\rceil$ are polynomial in $d$, $\log(1/\zeta)=O(r\log b)$, and the game has polynomially many rows and monomials (the number of monomials per coordinate depends only on the constant $p$).
-- source:
--   Anagnostides–Daskalakis–Farina–Golowich–Sandholm–Zhang, The Complexity of Correlated Equilibria Beyond Normal-Form Games, arXiv:2605.17665 (STOC 2027 submission #988), p.18 and p.25 ("N = poly(n)")

import Mathlib
import Definitions.hex_4b.hex_94.Def_CEPolytopeHard_Red
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

set_option autoImplicit false

namespace CEPolytopeHard.Red

/-- **The instance map of Theorem 4 is polynomial-time computable** (Anagnostides–Daskalakis–Farina–
Golowich–Sandholm–Zhang, *The Complexity of Correlated Equilibria Beyond Normal-Form Games*,
arXiv:2605.17665, p.25: "The polytope has O(drm) variables and inequalities, and the utilities
contain O(dr) monomials. Thus, N = poly(n)"; p.18: "The construction takes time polynomial in the
input and log K"). For positive constants `τ`, `δc` and a fixed exponent `e`, the map
`instMapCore τ δc e`, which on input `1^a 0 s` outputs the code of the game built from the circuit
coded by `s` with `R0·(1 + a)` layers, is polynomial-time computable on Cook's machines. -/
theorem poly_inst (τ δc : ℚ) (hτ : 0 < τ) (hδ : 0 < δc) (e : ℕ) :
    CookPvsNP.PolyTimeComputable (instMapCore τ δc e) := by sorry

end CEPolytopeHard.Red
