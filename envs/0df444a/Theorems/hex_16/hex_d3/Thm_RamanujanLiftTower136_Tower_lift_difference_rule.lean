-- Prove2me | Theorems.hex_16.hex_d3.Thm_RamanujanLiftTower136_Tower_lift_difference_rule
-- name    : RamanujanLiftTower136.Tower.lift_difference_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:43.833309+00:00
-- url     : https://prove2.me/theorems/16d3eb9d-c7c1-5ab4-b9c6-a1960372f174
-- title:
--   $f_j(t+2^n)-f_j(t)\equiv2^n \pmod{2^{n+1}}$ and parity of the generator matrices
-- statement:
--   This is the congruence behind the straight/crossed rule (6.4) in the proof of Proposition 6.2, together with the parity facts for the generator matrices in (4.2).
--
--   1. **The two sheets are exchanged.** Let $n\ge0$ and let $a,\beta,c,e\in\mathbb Z$ with $a,e$ odd. Consider the neighbor rule
--   $$f(t)=(at+\beta)(2ct+e)^{-1}\pmod{2^{n+1}}$$
--   of (4.2), where $\beta=b/2$ and the inverse exists because $2ct+e$ is odd. Then for every $t\in\mathbb Z/2^{n+1}$,
--   $$f(t+2^n)-f(t)\equiv 2^n\pmod{2^{n+1}} .$$
--   So the two lifts $t$ and $t+2^n$ of a vertex modulo $2^n$ are sent to the two different lifts of $f(t)\bmod 2^n$. This is why reduction modulo $2^n$ is a two-sheeted cover, and why the lift bit $\beta_n(t,j)=\lfloor u/2^n\rfloor$ describes the rotation map at level $n+1$.
--
--   2. **Parity of the generators.** If $g=\begin{pmatrix}a&b\\c&e\end{pmatrix}$ has scalar reduction modulo $2$ (so $b,c$ are even) and odd determinant $ae-bc$, then $a$ and $e$ are odd.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, proof of Proposition 6.2: 'The difference identity in Lemma 6.1, with u = t + 2^n, gives f_j(t + 2^n) − f_j(t) ≡ 2^n (mod 2^{n+1}) because the quotient multiplying 2^n is odd. This proves equation (6.4).'; Section 4 after (4.2): 'The matrices g_j are in GL2(Z2) and have odd determinant π. Their reduction modulo 2 is scalar, so a_j, e_j are odd and b_j, c_j are even.'

import Mathlib

theorem RamanujanLiftTower136.Tower.lift_difference_rule :
    (∀ (n : ℕ) (a β c e : ℤ), Odd a → Odd e → ∀ t : ZMod (2 ^ (n + 1)),
      (fun s : ZMod (2 ^ (n + 1)) =>
          ((a : ZMod (2 ^ (n + 1))) * s + β) * ((2 : ZMod (2 ^ (n + 1))) * c * s + e)⁻¹) (t + 2 ^ n) -
        (fun s : ZMod (2 ^ (n + 1)) =>
          ((a : ZMod (2 ^ (n + 1))) * s + β) * ((2 : ZMod (2 ^ (n + 1))) * c * s + e)⁻¹) t = 2 ^ n) ∧
    (∀ a b c e : ℤ, Even b → Even c → Odd (a * e - b * c) → Odd a ∧ Odd e) := by sorry
