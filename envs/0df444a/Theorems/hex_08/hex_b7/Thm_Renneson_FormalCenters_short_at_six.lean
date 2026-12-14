-- Prove2me | Theorems.hex_08.hex_b7.Thm_Renneson_FormalCenters_short_at_six
-- name    : Renneson.FormalCenters.short_at_six
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.860264+00:00
-- url     : https://prove2.me/theorems/08b7e074-3b60-54e7-b92b-2cc882bf90a0
-- title:
--   At a center with at least six arrows there is no path of three arrows
-- statement:
--   Let $M$ be any natural number (no positivity is assumed; for $M=0$ the ring $\mathbb{Z}/0\mathbb{Z}$ is $\mathbb{Z}$) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$. For a *center* $c\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and let $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`) be its *domain*: the inputs of the arrows $b\to 2b-c$ joining two elements of $A$, so that $|D_c|$ is the number of arrows at $c$. Assume:
--
--   1. $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   2. (`NoFour A`) no center has four consecutive distinct labels: there are no $c,b$ such that $b,\ s_c(b),\ s_c^2(b),\ s_c^3(b)$ all lie in $A$ and are pairwise distinct. (Formally: whenever $b,\ s_c(b),\ s_c^2(b)\in D_c$, which says exactly that the four elements lie in $A$, they are not pairwise distinct.)
--   3. $c$ is a center with $|D_c|\ge6$.
--
--   **Conclusion** (`Short A c`).
--   $$\forall b\in D_c:\qquad s_c(b)\in D_c\ \Longrightarrow\ s_c^2(b)\notin D_c .$$
--   Equivalently, there is no $b$ with $b,\ s_c(b),\ s_c^2(b),\ s_c^3(b)$ all in $A$. In particular the arrows at $c$ contain no cycle (a loop, two-cycle or three-cycle would produce such a $b$) and no path of three arrows, so every component is a path of at most two arrows. Note that `NoFour` only forbids four *distinct* consecutive labels; the content here is that the non-distinct cases, which are cycles of length at most three, cannot occur at a center with six or more arrows.
--
--   Role: this is the step "for $r\ge6$ only paths of at most two edges remain" in the proof of Lemma 5.1. Formally it combines `NoFour` (a three-arrow path must return to its start) with the exclusion of cycles of length two (`no_two`) and three at large centers. It is used to choose the anchor in the proof of the center lemma (`centers`) and in the analysis of size-six centers at $n=10,12$ in Sections 7.4 and 9.5.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCenters.short_at_six` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCenters/Cycles.lean#L101-L104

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

theorem short_at_six (board : Board A) (h : NoFour A) (size : 6 ≤ (domain A c).card) :
    Short A c := by sorry
end
end FormalCenters

end Renneson
