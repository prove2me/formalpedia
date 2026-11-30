-- Prove2me | Theorems.hex_03.hex_fa.Thm_LefebvreVariations_carmichael_of_dvd_1806_sq_phi_lt_ford
-- name    : LefebvreVariations.carmichael_of_dvd_1806_sq_phi_lt_ford
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:41:32.437906+00:00
-- url     : https://prove2.me/theorems/03fa68d9-cd69-42c3-a827-fd6feaab4ef7
-- title:
--   Lefebvre's variations, No. 324 — on a theme by Carmichael: Carmichael's conjecture for $1806^2 \mid n$ and $\varphi(n)<10^{10^{10}}$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $n$ be a positive integer divisible by $1806^2 = (2\cdot 3\cdot 7\cdot 43)^2$ and with $\varphi(n) < 10^{10^{10}}$. Then there is an integer $m \ne n$ with $\varphi(m)=\varphi(n)$.
--
--   This is the finite (but astronomically large) range of Carmichael's totient conjecture settled by K. Ford (1999, Theorem 6: a totient value with exactly one preimage is at least $10^{10^{10}}$), cut down by the elementary fact that a counterexample is divisible by $1806^2$: if $p$ is prime, $(p-1)^2 \mid n$ and $p^2 \nmid n$, then $n$ has a partner $m \ne n$ with $\varphi(m)=\varphi(n)$ (take $m=p\,n/(p-1)$ if $p\nmid n$ and $m=(p-1)\,n/p$ if $p\parallel n$), and applying this with $p=2,3,7,43$ forces $2^2,3^2,7^2,43^2 \mid n$. The statement is believed true: it follows from Ford's theorem, whose proof extends the Schlafly–Wagon method (Math. Comp. 1994, range $10^{10^7}$) by a large computation on the structure of counterexamples.
--
--   **Formalization Note** Written with Mathlib's `Nat.totient` and the natural-number literals `1806 ^ 2` and `10 ^ (10 ^ 10)` (the latter must never be evaluated, only compared). The hypothesis `hphi` bounds the totient value $\varphi(n)$, not $n$, matching Ford's bound on the value $m=\varphi(n)$. The conclusion is exactly that of `CarmichaelConjecture.carmichael_conjecture`.
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `CarmichaelConjecture.ford_multiplicity_bound` (Ford's lower bound $10^{10^{10}}$ for a totient value of multiplicity one). If $n$ were the only positive preimage of $\varphi(n)<10^{10^{10}}$, the elementary lemma gives $1806^2 \mid n$, and this statement then provides a second preimage, a contradiction. It is a special case of Carmichael's conjecture, and the base statement follows from it together with the proved elementary lemma.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). R. D. Carmichael, On Euler's φ-function, Bull. Amer. Math. Soc. 13 (1907) 241–243, and Note on Euler's φ-function, Bull. Amer. Math. Soc. 28 (1922) 109–110 (the conjecture, and the divisibility of a counterexample by the squares of 2, 3, 7, 43, ...); V. L. Klee, On a conjecture of Carmichael, Bull. Amer. Math. Soc. 53 (1947) 1183–1186; A. Schlafly and S. Wagon, Carmichael's conjecture on the Euler function is valid below 10^{10,000,000}, Math. Comp. 63 (1994) 415–419; K. Ford, The number of solutions of φ(x)=m, Ann. of Math. (2) 150 (1999) 283–311 (Theorem 6: a totient value of multiplicity one is at least 10^{10^{10}}; and V_1(x) ≫ V(x) as soon as one exists). Origin of this statement: it is the missing step of a reduction of CarmichaelConjecture.ford_multiplicity_bound, a milestone of the mission CarmichaelConjecture.carmichael_conjecture. The reduction proves in Lean that a unique preimage n of a totient value is divisible by 1806^2 (if p is prime, (p-1)^2 | n and p^2 does not divide n, then n has a partner with the same totient; apply to p = 2, 3, 7, 43), and deduces the bound from this statement.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem carmichael_of_dvd_1806_sq_phi_lt_ford {n : ℕ} (hn : 0 < n)
    (hd : 1806 ^ 2 ∣ n) (hphi : Nat.totient n < 10 ^ (10 ^ 10)) :
    ∃ m, m ≠ n ∧ Nat.totient m = Nat.totient n := by
  sorry

end LefebvreVariations
