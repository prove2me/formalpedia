-- Prove2me | Theorems.hex_0c.hex_65.Thm_Renneson_FormalSteps_last
-- name    : Renneson.FormalSteps.last
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:57.946841+00:00
-- url     : https://prove2.me/theorems/0c656954-1520-5eb5-9bb6-b728c1ffa6d9
-- title:
--   Proper higher exchanges of unmatched steps: $2^{j+2}F^{\mathrm{prop}}_{-1,j}\le V_j-B_j+[j=2]T$
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. Assume $n\ge2$ and that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. Assume also `NoFour A`: there are no $c,b$ with $b,b_1,b_2\in D_c$ and $b,b_1,b_2,b_3$ pairwise distinct, where $D_c=\{b\in A: 2b-c\in A\}$ (`domain A c`), $b_0=b$, $b_{k+1}=2b_k-c$. Let $j\ge2$ be a natural number.
--
--   *Pair classes.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). Write $V_j=p_{-1,j}$ and $B_j=p_{1,j}$.
--
--   *Masses.* For $r\ge2$ let $x_{-1,j,0,r}$ (`profile A (.mass (-1) j 0 r)`) be $\frac{1}{2d\,4^r}$ times the total number of full exchanges of rank $r$ and type $0$ (proper: $b\notin P$, $a\notin Q$), summed over the ordered pairs $(b,a)$ of class $(-1,j)$. The proper part `properPart n (profile A) (-1) j` is $F^{\mathrm{prop}}_{-1,j}=\sum_{r=j}^{\lfloor (n-2)/2\rfloor}x_{-1,j,0,r}$. The triangle frequency $T$ (`profile A .tri`) is $\frac1d\sum_{c:\,|D_c|=5}|\mathrm{Tri}_c|$, where $\mathrm{Tri}_c=\{b\in D_c:\ b_1\in D_c,\ b_2\in D_c,\ b_3=b,\ b_1\neq b\}$ (`triangles A c`) is the set of arrows at $c$ lying on a cycle of length three.
--
--   **Statement.**
--   $$2^{j+2}\sum_{r=j}^{\lfloor (n-2)/2\rfloor}x_{-1,j,0,r}\;\le\;V_j-B_j+\begin{cases}T,& j=2,\\0,& j\ge3.\end{cases}$$
--
--   Role: this is the last inequality of (E9): steps of class $(-1,j)$ that are last steps of paths carry no proper exchange, while each remaining (isolated) step carries proper mass at most $2^{-j-2}$ by (E6); the isolated steps are counted by $V_j-B_j+[j=2]T$ through `unmatched_count` and the matched count. It is the field `last` (used for $2\le j\le4$) of `Layout.profile_bounds`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.last` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Proper.lean#L45-L50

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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable [NeZero M] {j : ℕ}

theorem last (board : Board A) (noFour : NoFour A) (size : 2 ≤ A.card) (big : 2 ≤ j) :
    2^(j+2)*properPart A.card (profile A) (-1) j ≤
      unmatched (profile A) j - singleMatch (profile A) j + (if j = 2 then profile A .tri else 0) := by sorry
end
end FormalSteps

end Renneson
