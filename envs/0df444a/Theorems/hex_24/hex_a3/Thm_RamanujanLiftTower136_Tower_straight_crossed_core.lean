-- Prove2me | Theorems.hex_24.hex_a3.Thm_RamanujanLiftTower136_Tower_straight_crossed_core
-- name    : RamanujanLiftTower136.Tower.straight_crossed_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:09:40.698647+00:00
-- url     : https://prove2.me/theorems/24a35edf-2c39-5729-88fd-0f2f3da690f7
-- title:
--   (6.4): $\mathrm{Rot}_{n+1}((t,b),j)=((y,b\oplus\beta),j^*)$ and $\beta_n(t,j)=\beta_n(y,j^*)$
-- statement:
--   This formalizes the combinatorial core of the straight/crossed rule (6.4) and the reverse-edge identity $\beta_n(t,j)=\beta_n(y,j^*)$ in Proposition 6.2.
--
--   **Setting.** Let $F$ be a map of $\mathbb Z/2^{n+1}$, playing the role of the neighbor rule $f_j \bmod 2^{n+1}$, and let $G$ be a left inverse of $F$, playing the role of $f_{j^*}=f_j^{-1}$. Assume the two-sheet compatibility
--   $$F(s+2^n)=F(s)+2^n\qquad(s\in\mathbb Z/2^{n+1}),$$
--   which is the congruence $f_j(t+2^n)\equiv f_j(t)+2^n \pmod{2^{n+1}}$ obtained from the dyadic isometry. For $0\le t<2^n$ write $F(t)=y+\beta 2^n$ with $0\le y<2^n$ and $\beta=\beta_n(t,j)\in\{0,1\}$, as in (6.2)–(6.3). Label the lifted vertices by $t+b2^n\leftrightarrow(t,b)$.
--
--   **Statement.**
--
--   1. **Rotation rule (6.4).** For every $t$ and $b\in\{0,1\}$,
--   $$F(t+b2^n)=y+(b\oplus\beta)\,2^n ,$$
--   i.e. $\operatorname{Rot}_{n+1}((t,b),j)=((y,b\oplus\beta_n(t,j)),j^*)$.
--
--   2. **Reverse-edge identity.** For $0\le t<2^n$, the inverse rule applied to $y$ returns to $t$ at level $n$, with the same lift bit:
--   $$G(y)=t+\beta2^n,\qquad\text{so}\qquad \beta_n(y,j^*)=\beta_n(t,j).$$
--   Hence the signs $\sigma_n=(-1)^{\beta_n}$ agree on the two orientations of each edge.
--
--   **Formalization Note** Residues are represented through `ZMod.val`; the lift bit is the quotient `val / 2^n` and the lower residue is `val % 2^n`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 6, (6.2)–(6.4) and Proposition 6.2: 'Rot_{n+1,p}((t,b),j) = ((y, b ⊕ β_n(t,j)), j*). Moreover, β_n(t,j) = β_n(y,j*) ... The difference identity in Lemma 6.1, with u = t + 2^n, gives f_j(t + 2^n) − f_j(t) ≡ 2^n (mod 2^{n+1}) ... This proves equation (6.4). Applying the inverse permutation to the lifted edge proves the reverse-edge identity.'

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RamanujanLiftTower136.Tower
theorem straight_crossed_core :
    ∀ (n : ℕ) (F G : ZMod (2 ^ (n + 1)) → ZMod (2 ^ (n + 1))), (∀ s, G (F s) = s) → (∀ s, F (s + 2 ^ n) = F s + 2 ^ n) →
      (∀ t b : ℕ, b < 2 →
        F ((t + b * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1))) =
          (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n + ((b + (F (t : ZMod (2 ^ (n + 1)))).val / 2 ^ n) % 2) * 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))) ∧
      (∀ t : ℕ, t < 2 ^ n →
        (G (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val / 2 ^ n = (F (t : ZMod (2 ^ (n + 1)))).val / 2 ^ n ∧ (G (((F (t : ZMod (2 ^ (n + 1)))).val % 2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))).val % 2 ^ n = t) := by sorry
end RamanujanLiftTower136.Tower
