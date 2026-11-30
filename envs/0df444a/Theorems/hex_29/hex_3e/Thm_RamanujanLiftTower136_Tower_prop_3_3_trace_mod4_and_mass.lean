-- Prove2me | Theorems.hex_29.hex_3e.Thm_RamanujanLiftTower136_Tower_prop_3_3_trace_mod4_and_mass
-- name    : RamanujanLiftTower136.Tower.prop_3_3_trace_mod4_and_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:14.62815+00:00
-- url     : https://prove2.me/theorems/293e1651-8f63-5fb4-96a7-2419165760c1
-- title:
--   Trace $\equiv 2 \pmod 4$ for determinant-one units, and the mass value $2^{m-2}$
-- statement:
--   This collects two arithmetic steps of Proposition 3.3.
--
--   1. **Local trace at $Q$.** If $x,y\in\mathbb{Z}/4\mathbb{Z}$ satisfy $xy=1$, then $x+y=2$. Modulo 4, a determinant-one unit of the standard Eichler order of level $2^m$ with $m\ge 2$ is upper triangular, and its diagonal entries $x,y$ satisfy $xy\equiv1$. Hence its trace is $\equiv 2\pmod 4$.
--
--   2. **Mass value.** For every integer $m\ge2$,
--
--   $$
--   \frac12\cdot\frac13\cdot 2^m\Big(1+\frac1{N(Q)}\Big)=2^{m-2}\qquad\text{with } N(Q)=2.
--   $$
--
--   This is the value the definite Eichler mass formula gives for an Eichler order of level $Q^m$ over $\mathbb{Q}(\sqrt{17})$, using $\zeta_F(-1)=1/3$. With $m=n+2$ it yields $|\mathrm{Cl}(E_n)|=2^n$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3, proof of Proposition 3.3 (Arithmetic base data), following [KV26a, Lemma 7.1]: 'Its two diagonal entries therefore have sum 2 (mod 4)' and '|Cl(R)| = 1/2 · 1/3 · 2^m (1 + 1/N(Q)) = 2^{m−2}'

import Mathlib

theorem RamanujanLiftTower136.Tower.prop_3_3_trace_mod4_and_mass :
    (∀ x y : ZMod 4, x * y = 1 → x + y = 2) ∧
    (∀ m : ℕ, 2 ≤ m → (1 / 2 : ℚ) * (1 / 3) * 2 ^ m * (1 + 1 / 2) = 2 ^ (m - 2)) := by sorry
