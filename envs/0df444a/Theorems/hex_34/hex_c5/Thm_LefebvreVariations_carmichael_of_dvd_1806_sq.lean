-- Prove2me | Theorems.hex_34.hex_c5.Thm_LefebvreVariations_carmichael_of_dvd_1806_sq
-- name    : LefebvreVariations.carmichael_of_dvd_1806_sq
-- status  : Open
-- author  : @Secousses
-- created : 2026-11-27T07:40:58.928725+00:00
-- url     : https://prove2.me/theorems/34c59b8e-5d2b-519e-b0d3-0ba1cdcb744b
-- title:
--   Lefebvre's variations, No. 323 — on a theme by Carmichael: Carmichael's totient conjecture for $n$ divisible by $1806^2$
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $n$ be a positive integer divisible by $1806^2 = (2\cdot 3\cdot 7\cdot 43)^2 = 2^2 3^2 7^2 43^2$. Then there is an integer $m \ne n$ with $\varphi(m)=\varphi(n)$, where $\varphi$ is Euler's totient function.
--
--   This is Carmichael's totient conjecture (no totient value is attained exactly once) restricted to the only integers that can possibly be counterexamples. Indeed, for a prime $p$, if $(p-1)^2 \mid n$ and $p^2 \nmid n$, then $n$ has a partner: if $p \nmid n$, write $n=(p-1)j$ with $(p-1)\mid j$ and take $m=pj$; if $p \parallel n$, write $n=pj$ and take $m=(p-1)j$ (in both cases $\varphi(m)=(p-1)\varphi(j)=\varphi(n)$). Applying this to $p=2,3,7,43$ in turn shows that a counterexample to the conjecture is divisible by $2^2$, then $3^2$, then $7^2$, then $43^2$, hence by $1806^2$. So the statement below is equivalent to Carmichael's conjecture; it is the form in which every case settled by this elementary chain has been removed. Ford (1999) proved it for all $n$ with $\varphi(n)<10^{10^{10}}$.
--
--   **Formalization Note** Written with Mathlib's `Nat.totient`. The hypothesis `hn : 0 < n` restricts to positive $n$, as in the conjecture, and `hd : 1806 ^ 2 ∣ n` is divisibility by $3\,261\,636$. The conclusion is exactly that of the platform statement `CarmichaelConjecture.carmichael_conjecture`; the witness $m$ is any natural number (it is automatically positive since $\varphi(n)>0$).
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `CarmichaelConjecture.carmichael_conjecture` (Carmichael's totient conjecture). The base statement reduces to this one: a counterexample must be divisible by $4$, $9$, $49$ and $1849$ by the elementary lemma above (for $p=2$ this covers $n$ odd and $n \equiv 2 \pmod 4$), i.e. by $1806^2$, which is exactly the hypothesis here. It is a special case of the base statement, and the base statement follows from it together with the proved cases.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). R. D. Carmichael, On Euler's φ-function, Bull. Amer. Math. Soc. 13 (1907) 241–243, and Note on Euler's φ-function, Bull. Amer. Math. Soc. 28 (1922) 109–110 (the conjecture, and the divisibility of a counterexample by the squares of 2, 3, 7, 43, ...); V. L. Klee, On a conjecture of Carmichael, Bull. Amer. Math. Soc. 53 (1947) 1183–1186; A. Schlafly and S. Wagon, Carmichael's conjecture on the Euler function is valid below 10^{10,000,000}, Math. Comp. 63 (1994) 415–419; K. Ford, The number of solutions of φ(x)=m, Ann. of Math. (2) 150 (1999) 283–311 (Theorem 6: a totient value of multiplicity one is at least 10^{10^{10}}; and V_1(x) ≫ V(x) as soon as one exists). Origin of this statement: it is the missing step of a reduction of CarmichaelConjecture.carmichael_conjecture (the goal of the mission). The reduction proves, in Lean, that a counterexample to Carmichael's conjecture is divisible by 4, 9, 49 and 1849 (a lemma of Carmichael–Klee type: if p is prime, (p-1)^2 | n and p^2 does not divide n, then n has a partner with the same totient), and deduces the conjecture from this statement.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem carmichael_of_dvd_1806_sq {n : ℕ} (hn : 0 < n) (hd : 1806 ^ 2 ∣ n) :
    ∃ m, m ≠ n ∧ Nat.totient m = Nat.totient n := by
  sorry

end LefebvreVariations
