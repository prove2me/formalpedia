-- Prove2me | Theorems.hex_0e.hex_20.Thm_LefebvreVariations_lehmer_three_dvd_fourteen
-- name    : LefebvreVariations.lehmer_three_dvd_fourteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:46:50.050906+00:00
-- url     : https://prove2.me/theorems/0e20767c-03fb-458a-87bf-e4eba90a25f3
-- title:
--   Lefebvre's variations, No. 328 — on a theme by Lehmer: composite solutions of $\varphi(n)\mid n-1$ divisible by $3$ have at least $14$ prime factors
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   Let $n>1$ be a composite integer with $3\mid n$ and $\varphi(n)\mid n-1$, where $\varphi$ is Euler's totient function. Then $n$ has at least $14$ distinct prime factors:
--   $$
--   \omega(n)\ \ge\ 14 .
--   $$
--
--   In fact much more is known when $3\mid n$: Wall (1980) showed $\omega(n)\ge 40$, and Hagis (1988) $\omega(n)\ge 1991$ (with $n>10^{1937042}$). The statement here is only the threshold $14$ of the Cohen–Hagis theorem, in the case $3\mid n$. It is one half of a case split of that theorem according to $3\mid n$ or $3\nmid n$ (the other half is the companion statement `lehmer_three_coprime_fourteen`).
--
--   **Formalization Note** `Nat.totient` and `Nat.primeFactors n` (a `Finset`, whose `card` is $\omega(n)$) are Mathlib's. The hypothesis `¬ Nat.Prime n` makes $n$ composite; the divisibility $3\mid n$ is `3 ∣ n`.
--
--   **Why this is a Lefebvre variation.** It is the missing step of a Lean-verified reduction of the open statement `LehmerTotient.cohen_hagis_bound` (the Cohen–Hagis bound $\omega(n)\ge 14$). The base statement splits by cases on $3\mid n$ into this statement and its companion for $3\nmid n$ (`lehmer_three_coprime_fourteen`), both needed. This one is the special case $3\mid n$ of the base statement, where much stronger bounds are known.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre.
-- source:
--   Posed by Erwan Lefebvre (series Lefebvre's variations). D. H. Lehmer, On Euler's totient function, Bull. Amer. Math. Soc. 38 (1932) 745–751; E. Lieuwens, Do there exist composite numbers M for which kφ(M)=M−1 holds?, Nieuw Arch. Wisk. (3) 18 (1970) 165–169; G. L. Cohen and P. Hagis Jr., On the number of prime factors of n if φ(n)|n−1, Nieuw Arch. Wisk. (3) 28 (1980) 177–185; D. W. Wall, Conditions for φ(N) to properly divide N−1, in A Collection of Manuscripts Related to the Fibonacci Sequence (1980) 205–208; P. Hagis Jr., On the equation M·φ(n)=n−1, Nieuw Arch. Wisk. (4) 6 (1988) 255–261 (references quoted from memory, to be checked before publication). Origin of this statement: it is the missing step (one of two complementary case statements, the other being LefebvreVariations.lehmer_three_coprime_fourteen) of a reduction of LehmerTotient.cohen_hagis_bound (a composite solution of φ(n)|n−1 has at least 14 prime factors), a milestone of the mission LehmerTotient.lehmer_totient. The reduction is the case split on 3 ∣ n.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem lehmer_three_dvd_fourteen {n : Nat} (hn : 1 < n) (hcomp : ¬ Nat.Prime n)
    (h3 : 3 ∣ n) (h : Nat.totient n ∣ n - 1) :
    14 ≤ (Nat.primeFactors n).card := by
  sorry

end LefebvreVariations
