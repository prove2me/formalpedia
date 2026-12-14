-- Prove2me | Theorems.hex_03.hex_a0.Thm_Renneson_FormalSteps_Layout_tails
-- name    : Renneson.FormalSteps.Layout.tails
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:01.682895+00:00
-- url     : https://prove2.me/theorems/03a00b8c-d747-5ee3-a6c1-ed0a55138b16
-- title:
--   Exceptional centers for the pivot tails at $n=7$ and $n\in\{10,12\}$
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. For a center $c\in\mathbb Z/M\mathbb Z$ let $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`), $b_0=b$, $b_{k+1}=2b_k-c$, and $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`, arrows followed by another arrow); $\mathrm{Tri}_c=\{b\in D_c:\ b_1\in D_c,\ b_2\in D_c,\ b_3=b,\ b_1\neq b\}$ (`triangles A c`) is the set of arrows at $c$ lying on a cycle of length three.
--
--   Assume `Layout A`, which bundles seven conditions: (a) $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. (b) $n\ge2$. (c) `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). (d) `SixBound A`: $|D_c|\le6$ for every $c$. (e) `FewPaths A`: $|\mathrm{St}_c|\le2$ whenever $|D_c|=6$. (f) `Packing A`: every $b\in\mathbb Z/M\mathbb Z$ lies in at most three domains $D_c$ with $|D_c|\ge3$, and $D_c\cap D_{c'}=\emptyset$ whenever $c\neq c'$, $|D_c|\ge4$ and $|D_{c'}|\ge3$. (g) `Exclusive A`: there are no distinct centers $c\neq c'$ with $|D_c|=6$ and either $|D_{c'}|=6$ and $10\le n\le14$, or $|D_{c'}|=5$ and $10\le n\le12$, or $|D_{c'}|=4$ and $n=10$.
--
--   *Profile quantities.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). Write $B_4=p_{1,4}$, $I_6=p_{-1,5}+2p_{1,4}$ and $H=d\,I_6/6$ (`H6`). The triangle frequency $T$ (`profile A .tri`) is $\frac1d\sum_{c:\,|D_c|=5}|\mathrm{Tri}_c|$.
--
--   **Statement** (`TailCenters A (profile A)`). Both of the following hold.
--   $$\text{(i)}\quad n=7,\ T>0\ \Longrightarrow\ 21\,T\le3\ \text{ and }\ \exists c:\ |D_c|=5,\ |\mathrm{Tri}_c|=3,\ \mathrm{St}_c\subseteq\mathrm{Tri}_c;$$
--   $$\text{(ii)}\quad n\in\{10,12\},\ H>0\ \Longrightarrow\ \exists c:\ |D_c|=6,\ \nexists\, b\ \text{with}\ b,b_1,b_2\in D_c,\ \ |\mathrm{St}_c|=d\,B_4,\ \ H=1.$$
--   In (i), $d=21$, so $21T\le3$ says there are at most three triangle arrows in total at centers of size five; the center $c$ has a triangle and every followed arrow at $c$ lies on it. In (ii), no arrow at $c$ is followed by a followed arrow (no three consecutive arrows), and the number of followed arrows at $c$ equals $d\,B_4$.
--
--   Role: these are the center configurations used in Section 9.5 to bound the number of sums with many pivots ($L_4(3,0)\ge21T$, $L_4(0,3)\ge7T$ at $n=7$, and the table at $n=10,12$). Together with `Layout.profile_bounds` it is the input of the exact certificate of Section 9.6 for $6\le n\le99$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.Layout.tails` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Ten.lean#L84-L86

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

variable [NeZero M]
namespace Layout
variable (h : Layout A)
include h

theorem tails : TailCenters A (profile A) := by sorry
end Layout
end
end FormalSteps

end Renneson
