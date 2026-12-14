-- Prove2me | Theorems.hex_2f.hex_00.Thm_Renneson_Fonollosa_injective_classification
-- name    : Renneson.Fonollosa.injective_classification
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.59191+00:00
-- url     : https://prove2.me/theorems/2f006403-40e8-5405-b461-c42887369370
-- title:
--   Theorem 2.1: valid sets with injective doubling are the two basic forms
-- statement:
--   Let $M\ge 1$ be an integer and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ elements; write $\sigma(A)=\sum_{a\in A}a$. The set $A$ is *valid* (`Valid`) if for every $m:\mathbb{Z}/M\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$ one has $m(a)=1$ for all $a\in A$; that is, $A$ itself is the only multiset of $n$ elements of $A$ with sum $\sigma(A)$. Doubling is injective on $A$ (`DoubleInj`) if $x+x=y+y$ with $x,y\in A$ forces $x=y$. The set $A$ is *affinely equivalent* to $B$ (`AffineEquivalent A B`, written $A\sim B$) if there are $u,v\in\mathbb{Z}/M\mathbb{Z}$ with $u$ a unit and $\{ux+v : x\in A\}=B$.
--
--   **Theorem** (`InjectiveBaseTheorem`). Suppose $n\ge 6$, $M<2^n$, $A$ is valid and doubling is injective on $A$. Then
--
--   $$\Bigl(M=2^n-1\ \text{and}\ A\sim B_n\Bigr)\quad\text{or}\quad\Bigl(n\ \text{even},\ M=2h\ \text{for a natural number}\ h\ \text{with}\ h+1=2^{n-1},\ \text{and}\ A\sim E_n\Bigr),$$
--
--   where all entries are read in $\mathbb{Z}/M\mathbb{Z}$, $B_n=\{2^i : 0\le i<n\}$ (`binaryCoins n M`) and $E_n=\{h\}\cup\{2^i : 1\le i\le n-1\}$ (the set `insert h (evenCycle (n-1) M)`, where `evenCycle r M` $=\{2\cdot 2^i : 0\le i<r\}$ is the image of `binaryCoins r M` under doubling).
--
--   The second alternative is the predicate `EvenException A`. In words: up to multiplication by a unit and a translation, $A$ is either the binary set $B_n$ at modulus $M=2^n-1$, or, for even $n$, the even exception $E_n=\{2^{n-1}-1,2,4,\dots,2^{n-1}\}$ at modulus $M=2^n-2$. No condition on the factorization of $M$ is assumed.
--
--   Role: this is Theorem 2.1 of the paper, the base theorem for injective doubling, whose proof occupies Sections 3–9: four consecutive labels at a center force a basic form (Lemma 3.1); otherwise each center has at most six arrows (Lemma 5.1), and the exchange counts and inequalities of Sections 6–9 exclude the remaining configurations. Through the antipodal projection and lifting of Section 2 it yields the full classification, the lower bound and `least_modulus`, from which the headline `minimum_modulus` (Theorem 1.1) follows.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Fonollosa.injective_classification` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/Fonollosa.lean#L19-L30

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

namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

theorem injective_classification : InjectiveBaseTheorem := by sorry
end Fonollosa

end Renneson
