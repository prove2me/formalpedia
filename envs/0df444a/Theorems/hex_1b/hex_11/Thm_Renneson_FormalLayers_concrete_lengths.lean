-- Prove2me | Theorems.hex_1b.hex_11.Thm_Renneson_FormalLayers_concrete_lengths
-- name    : Renneson.FormalLayers.concrete_lengths
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:56.738596+00:00
-- url     : https://prove2.me/theorems/1b11057a-803f-5e28-b1f3-a696b8ade36f
-- title:
--   The length-layer statistics of a set with unique subset sums satisfy (L1)–(L6)
-- statement:
--   Let $G$ be a finite abelian group and $A\subseteq G$ a finite set with $n=|A|$; write $N=2^n$, $d=\binom n2$, and $\sigma(W)$ for the sum of a finite multiset $W$. A *word* is a finite multiset of elements of $A$; its length counts multiplicity. Assume:
--   - (`UniqueSums A`) subset uniqueness: if $V\subseteq A$ and $W$ is a word with $|W|=|V|$ and $\sigma(W)=\sigma(V)$, then $W=V$;
--   - (`Doubling A`) $x+x=y+y$ with $x,y\in A$ forces $x=y$;
--   - $n\ge6$ and $|G|<2^n$.
--
--   Let $x$ be an arbitrary real vector indexed by the variable set `Var` of Section 9.6 (coordinates $p_{m,j}$, $x_{m,j,t,r}$, $R_{t,r}$, $T$, $U_s$, $q_k$, $v_{s,i}$, $Z_{s,i,j}$), and let $y$ (`withLayers A x`) be the vector that agrees with $x$ except that the following coordinates are replaced by statistics of $A$. Let $K_s$ (`repeated A s`) be the set of sums of words of length $s$ that are not sums of $s$-element subsets of $A$. For $z\in G$, a *plain* (resp. *triple*) pivot of $z$ at length $s$ is a label $b\in A$ with $z=2b+\sigma(V)$ for some $V\subseteq A$, $|V|=s-2$, $b\notin V$ (resp. $b\in V$); a label $a$ is *unused* at $(z,s)$ if no word of length $s$ and sum $z$ contains $a$. Then
--   - $U_s=|K_s|/N$, and $Z_{s,i,j}=\#\{z\in K_s$ with exactly $i$ plain and $j$ triple pivots$\}/N$;
--   - $v_{s,i}=\frac{1}{nN}\sum$ over $z\in K_s$ with exactly $i$ plain pivots of the number of labels unused at $(z,s)$;
--   - $q_k=\frac{1}{n(n-1)\binom{n-2}{k-1}}\sum_{S\subseteq A,\,|S|=k}\ \sum_{b\in S}\#\{a:\ a\text{ unused at }(\sigma(S)+b,\,k+1)\}$ for $1\le k<n$, and $q_k=0$ otherwise;
--   - $R_{t,r}=\frac{1}{2d\,4^r}\,\#\{(b,a,P,Q)\}$ over ordered pairs $b\neq a$ in $A$ and disjoint $P,Q\subseteq A$ with $|P|=|Q|=r$, $2b+\sigma(P)=2a+\sigma(Q)$ and $[b\in P]+[a\in Q]=t$ (full exchanges of type $t$ and rank $r$).
--
--   **Conclusion.** The vector $y$ satisfies the length profile (`LengthProfile n y`), i.e. all of the following.
--
--   Index ranges (Section 9.6): $\ell=\max(2,\lfloor n/2\rfloor-u)$ with $u=5$ for $n\le45$, $u=10$ for $46\le n\le80$ and $u=13$ for $n\ge81$; $h=\lfloor(n+1)/2\rfloor+1$; for a length $s$ let $X_s=\{(i,j)\in\mathbb{Z}_{\ge0}^2:\ i\le n-s+1,\ 0<i+j\le n\}$ for $s\ne2$ and $X_2=\{(1,0)\}$, and let all sums over $(i,j)$ run over $X_s$; exchange indices $(t,r)$ run over $t\in\{0,1,2\}$, $r\ge1$, $2r+2\le n+t$. Write $N=2^n$ and $d=\binom n2$.
--
--   - (bounds) every coordinate $U_s$, $Z_{s,i,j}$, $v_{s,i}$, $q_k$ (all indices) lies in $[0,1]$;
--   - (L1) $U_s+U_{n-s}+\bigl(\binom ns+1\bigr)/N\le1$ for $\ell\le s\le n-s\le h$, and $2U_s+\bigl(\binom ns+2\bigr)/N\le1$ for $\ell\le s\le h$ with $2s=n$;
--   - (pivot moments, $\ell\le s\le h$) $\sum Z_{s,i,j}\le U_s$, $\ \sum i\,Z_{s,i,j}=n\binom{n-1}{s-2}/N$, $\ \sum j\,Z_{s,i,j}=\tau_s/N$ with $\tau_2=0$ and $\tau_s=n\binom{n-1}{s-3}$ for $s\ge3$, and, for $\iota=0,1,2$, the second moments (L2)
--   $$\sum f_\iota(i,j)\,Z_{s,i,j}=\frac dN\sum_{t,r}4^r\rho_{s,t,r,\iota}\,R_{t,r},$$
--   where $f_0=\binom i2$, $f_1=ij$, $f_2=\binom j2$, and $\rho_{s,t,r,\iota}=\binom{2-t}{\iota-t}\binom{n+t-2-2r}{s+t-r-\iota-2}$ if $t\le\iota$ and $r+\iota+2\le s+t$, and $\rho_{s,t,r,\iota}=0$ otherwise;
--   - (L3), (L4) for $\ell<s\le h$ and $1\le i\le n-s+1$:
--   $$n\,v_{s,i}\le\sum_{j}\bigl(n-i-(s-2)-[i+j\ge2]\bigr)Z_{s,i,j},\qquad U_{s-1}+\frac{\binom{n-1}{s-2}}{N}+\sum_{i=1}^{n-s+1}v_{s,i}\le U_s,\qquad n\sum_{i=1}^{n-s+1}i\,v_{s,i}=\frac{n\binom{n-1}{s-2}(n-s+1)}{N}\,q_{s-1};$$
--   - (L5), (L6) with $e_{k,r}=4^r\binom{n-2r-2}{k-r-1}\binom{n-2}{k-1}^{-1}R_{0,r}$ for $r+1\le k\le n-r-1$ and $e_{k,r}=0$ otherwise (sums over $r\ge1$, $2r+2\le n$):
--   $$q_k+q_{n-k}+\sum_r e_{k,r}\ge1\quad(\ell\le k\le n/2),\qquad (k-1)\,q_k+\sum_r r\,e_{k,r}\le(k-1)\,q_{k-1}\quad(\ell<k\le n-\ell).$$
--
--   None of these constraints involves the coordinates $p_{m,j}$, $x_{m,j,t,r}$, $T$ that $y$ copies from $x$, which is why $x$ is arbitrary.
--
--   Role: these are the counting identities and inequalities of Sections 9.1–9.4 ((L1) from complementary sums, the pivot moments and (L2) from pairs of pivots, (L3)–(L4) from unused labels, (L5)–(L6) from complementary cuts and deletions), verified for the actual statistics of a hypothetical counterexample. They form the length-layer part of the linear system of Section 9.6; `concrete_profiles` combines them with the exchange and tail parts, and the certificates (L7) then exclude $6\le n\le99$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalLayers.concrete_lengths` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalLayers/NormalizeUses.lean#L87-L113

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalLayers
open Finset FormalCuts
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G] [AddCommGroup G] [Fintype G]
variable {A : Finset G} {s k i : ℕ} (x : Var → ℝ)

theorem concrete_lengths (hv : UniqueSums A) (hd : Doubling A) (hn : 6 ≤ A.card)
    (hm : Fintype.card G < 2^A.card) :
    LengthProfile A.card (withLayers A x) := by sorry
end
end FormalLayers

end Renneson
