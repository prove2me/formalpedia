-- Prove2me | Theorems.hex_0f.hex_f5.Thm_RamanujanLiftTower136_Tower_neighbor_rule_elementary_steps
-- name    : RamanujanLiftTower136.Tower.neighbor_rule_elementary_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:18.7899+00:00
-- url     : https://prove2.me/theorems/0ff56ae0-a08e-5f95-a148-71e1a22d04b5
-- title:
--   $|\mathbb P^1(\mathbb F_p)|=p+1$ and the neighbor rules $f_j$ permute $\mathbb Z/2^n$
-- statement:
--   This collects three elementary facts used in Lemma 4.1 and in the construction of the neighbor rules (4.2)–(4.3).
--
--   1. **Counting lines.** For every prime $p$, the projective line $\mathbb P^1(\mathbb F_p)$ of one-dimensional subspaces of $\mathbb F_p^2$ has exactly $p+1$ elements. This is the count of integral locally principal right $E_0$-ideals of reduced norm $P$, hence of the generators in $S_p$.
--
--   2. **Neighbor rules are permutations.** Let $n\ge0$, let $a,\beta,c,e\in\mathbb Z$ with $a$ and $e$ odd, and put $b=2\beta$. Then the map
--   $$t\longmapsto (a t+\beta)\,(2ct+e)^{-1}\pmod{2^n}$$
--   is a bijection of $\mathbb Z/2^n\mathbb Z$. Here $(2ct+e)^{-1}$ is the inverse modulo $2^n$, which exists because $2ct+e$ is odd. This is the neighbor rule $f_j(t)=(a_jt+b_j/2)(2c_jt+e_j)^{-1} \bmod 2^n$ of (4.2); for generators $g_j=\begin{pmatrix}a_j&b_j\\ c_j&e_j\end{pmatrix}$ with scalar reduction modulo 2, $a_j,e_j$ are odd and $b_j$ is even.
--
--   3. **Fractional-linear action.** In any commutative ring, if $v$ is an inverse of $2ct+e$, then
--   $$2at+b=(2ct+e)\cdot 2\big((at+b/2)v\big)\qquad (b=2\beta).$$
--   Together with the trivial identity for the second coordinate, this is the identity $g\binom{2t}{1}=(2ct+e)\binom{2f(t)}{1}$, which shows that the neighbor rule is the matrix action in the coordinate $2t$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 4: proof of Lemma 4.1 ('There are p + 1 choices, since F_p^2 has p^2 − 1 nonzero vectors ...'), equation (4.2) and the following paragraph ('g_j(2t,1) = (2c_j t + e_j)(2 f_j(t), 1)', 'The parity conditions and the odd determinant make each map a permutation modulo every power of 2')

import Mathlib

theorem RamanujanLiftTower136.Tower.neighbor_rule_elementary_steps :
    (∀ (p : ℕ) [Fact p.Prime], Nat.card (Projectivization (ZMod p) (Fin 2 → ZMod p)) = p + 1) ∧
    (∀ (n : ℕ) (a β c e : ℤ), Odd a → Odd e →
      Function.Bijective (fun t : ZMod (2 ^ n) =>
        ((a : ZMod (2 ^ n)) * t + β) * ((2 : ZMod (2 ^ n)) * c * t + e)⁻¹)) ∧
    (∀ (R : Type) [CommRing R] (a β c e t v : R), v * (2 * c * t + e) = 1 →
      2 * a * t + 2 * β = (2 * c * t + e) * (2 * ((a * t + β) * v))) := by sorry
