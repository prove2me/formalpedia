-- Prove2me | Theorems.hex_08.hex_04.Thm_Renneson_FormalCenters_no_two
-- name    : Renneson.FormalCenters.no_two
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:20:00.165228+00:00
-- url     : https://prove2.me/theorems/0804433e-94c9-5694-be57-fee3c8b9bf8e
-- title:
--   No cycle of two arrows at a center with at least four arrows
-- statement:
--   Let $M$ be any natural number (no positivity is assumed; for $M=0$ the ring $\mathbb{Z}/0\mathbb{Z}$ is $\mathbb{Z}$) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$. Assume that $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--
--   For $c,b\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and let $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`), the inputs of the arrows $b\to2b-c$ between elements of $A$. Let $c,b$ satisfy $|D_c|\ge4$ and $b\in D_c$. Then
--   $$s_c\bigl(s_c(b)\bigr)=2(2b-c)-c\ \neq\ b .$$
--   In words: at a center with at least four arrows, no arrow $b\to s_c(b)$ is followed by an arrow back to $b$, i.e. the arrows contain no cycle of length two. Since $s_c(b)=b$ implies $s_c(s_c(b))=b$, this also excludes a loop $b\to b$ (which occurs exactly when $b=c\in A$).
--
--   Role: in the paper a cycle of arrows has sum zero after translating the center to $0$, and a cycle of length $l$ cannot coexist with $2l$ arrows (proof of Lemma 5.1); for $l=2$ this is the present statement, recorded in Section 7.4 as "a two-cycle is possible only at $r\le3$". Formally it follows from the bound $|D_c|<2|S|$, valid for every nonempty $S\subseteq A$ with $\sigma(S)=|S|\,c$, applied to $S=\{b,s_c(b)\}$; it is used to classify the components of the arrows at large centers: in the exclusion of three-cycles at size six (`short_at_six`) and in the step and triangle counts of Section 7.4.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCenters.no_two` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCenters/Cycles.lean#L54-L67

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

namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

theorem no_two (board : Board A) (size : 4 ≤ (domain A c).card) (hb : b ∈ domain A c) :
    step c (step c b) ≠ b := by sorry
end
end FormalCenters

end Renneson
