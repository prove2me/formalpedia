-- Prove2me | Theorems.hex_2f.hex_02.Thm_Renneson_FormalSteps_count_by_center
-- name    : Renneson.FormalSteps.count_by_center
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:57.769775+00:00
-- url     : https://prove2.me/theorems/2f027d75-b171-5137-9fe6-babc62ffa493
-- title:
--   Oriented pairs with $j\ge2$ helpers counted as steps at their centers
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. Assume $n\ge2$ and that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$.
--
--   *Pair classes.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division).
--
--   *Sections.* For $c\in\mathbb Z/M\mathbb Z$ let $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`); each $b\in D_c$ is a step $b\to 2b-c$ at the center $c$. The section `sectionAt A c m j` is the set of steps at $c$ that are not loops, have match type $m$ and exactly $j$ helpers:
--   $$\Sigma_c(m,j)=\{\,b\in D_c:\ 2b-c\neq b,\ \operatorname{mt}(b,2b-c)=m,\ |H_{b,\,2b-c}|=j\,\}.$$
--
--   **Statement.** For every integer $m$ and every natural number $j\ge2$,
--   $$d\,p_{m,j}\;=\;\sum_{c\in\mathbb Z/M\mathbb Z}\bigl|\Sigma_c(m,j)\bigr|.$$
--   Equivalently, half the number of ordered pairs of class $(m,j)$ equals the total number, over all centers, of steps of match type $m$ with exactly $j$ helpers.
--
--   Role: this is the exact bookkeeping behind Section 7.4 of the paper, where for $j\ge2$ the orientation with $|H_{ba}|=j$ is unique and such oriented pairs are counted as steps at their centers $2b-a$. It converts the class frequencies $p_{m,j}$ into center counts, and is the first step of `unmatched_count` and of the analogous count for $p_{1,j}$, which in turn supply (E9)-(E12) in `Layout.profile_bounds`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.count_by_center` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Reindex.lean#L72-L77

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

variable {m : ℤ} {j : ℕ}

variable [NeZero M]

theorem count_by_center (board : Board A) (size : 2 ≤ A.card) (m : ℤ) (big : 2 ≤ j) :
    (pairs A.card : ℝ) * frac (profile A) m j =
      ∑ c : ZMod M, ((sectionAt A c m j).card : ℝ) := by sorry
end
end FormalSteps

end Renneson
