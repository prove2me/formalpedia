-- Prove2me | Theorems.hex_21.hex_33.Thm_NetworkEquilibriumCLS_LinearNash_encQuadratic_injective
-- name    : NetworkEquilibriumCLS.LinearNash.encQuadratic_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:51.547114+00:00
-- url     : https://prove2.me/theorems/21333b68-e464-4367-91f7-63eb49dde324
-- title:
--   The binary code of a rational quadratic is injective
-- statement:
--   Let $p=(Q,c)$ and $p'=(Q',c')$ be rational quadratics in dimensions $m$ and $m'$, with symmetric $Q\in\mathbb Q^{m\times m}$, $Q'\in\mathbb Q^{m'\times m'}$. If their binary codes coincide,
--   $$\operatorname{enc}(p)=\operatorname{enc}(p'),$$
--   then $m=m'$ and $p=p'$.
--
--   The code is the self-delimiting concatenation of the dimension, the rows of $Q$ and the vector $c$, with every rational written as sign, binary numerator and binary denominator. Injectivity lets a decoder of a search reduction recover the instance from its code: any answer quantified over an instance with a given code refers to the instance that produced the code.
--
--   **Formalization Note** Since $p$ and $p'$ live in different types `Quadratic m`, `Quadratic m'`, the conclusion is `m = m' ∧ HEq p p'`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.1 (p.6): Quadratic-KKT instances are given explicitly in binary

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash

theorem encQuadratic_injective : ∀ {m m' : ℕ} (p : Quadratic m) (p' : Quadratic m'),
    encQuadratic p = encQuadratic p' → m = m' ∧ HEq p p' := by sorry

end NetworkEquilibriumCLS.LinearNash
