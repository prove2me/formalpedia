-- Prove2me | Theorems.hex_16.hex_5b.Thm_RamanujanLiftTower136_Tower_prime_neighbor_count
-- name    : RamanujanLiftTower136.Tower.prime_neighbor_count
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-29T07:57:52.636873+00:00
-- url     : https://prove2.me/theorems/165b5468-d9b9-5574-b22a-0ed7fecd69e7
-- title:
--   Every locally principal $E_n$-ideal has exactly $p+1$ prime neighbors at $P$
-- statement:
--   Let $p\equiv 1\pmod{17}$ be prime, let $P=(p,\omega-s)$ be the prime of $\mathcal O_F$ of norm $p$, let $n\ge1$, and let $E_n$ be the level-$n$ Eichler order. For every locally principal right $E_n$-ideal $I$, the *prime neighbors* of $I$ are the locally principal right $E_n$-ideals $J$ such that
--
--   1. $J\subseteq I$,
--   2. $J_R=I_R$ at every finite prime $R\neq P$,
--   3. $\operatorname{nrd}(J)=P\,\operatorname{nrd}(I)$.
--
--   Then there are only finitely many prime neighbors, and exactly $p+1$ of them:
--
--   $$\#\{J : J \text{ is a prime neighbor of } I\}=p+1.$$
--
--   This is the counting part of Proposition 4.2. Locally at $P$, the order is $M_2(\mathcal O_{F,P})$, and the neighbors correspond to the $p+1$ cosets in $U\,\mathrm{diag}(\pi,1)\,U=\bigsqcup_{j=1}^{p+1}(x_j)_PU$, i.e. to the lines of $\mathbb F_p^2$. It makes the unnormalized Hecke operator $T_P$ a finite sum.
--
--   **Formalization Note** This is the second conjunct of `adjacency_is_hecke`, stated separately. `primeNeighbor` is the platform definition, with completions as closures of localized sets.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), p.17 (PDF p.18), Proposition 4.2 and its proof (local neighbor double coset U diag(π,1)U = ⊔_{j=1}^{p+1} (x_j)_P U). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem prime_neighbor_count (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n) (I : Set D)
    (hI : locallyPrincipal (levelOrder n) I) :
    {J : Set D | primeNeighbor p (levelOrder n) I J}.Finite ∧
    Nat.card {J : Set D // primeNeighbor p (levelOrder n) I J} = p+1 := by sorry
end RamanujanLiftTower136.Tower
