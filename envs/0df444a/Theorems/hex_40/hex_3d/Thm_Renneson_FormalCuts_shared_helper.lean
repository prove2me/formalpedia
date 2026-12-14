-- Prove2me | Theorems.hex_40.hex_3d.Thm_Renneson_FormalCuts_shared_helper
-- name    : Renneson.FormalCuts.shared_helper
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.870045+00:00
-- url     : https://prove2.me/theorems/403dda2a-04df-5f58-a46b-14c7b45ef7e2
-- title:
--   Helpers of the two orientations of a pair coincide
-- statement:
--   Let $M$ be any natural number (no positivity assumption; for $M=0$, Lean reads $\mathbb Z/0\mathbb Z$ as $\mathbb Z$), let $A$ be a finite subset of $\mathbb Z/M\mathbb Z$, and let $b,a,u,v\in\mathbb Z/M\mathbb Z$.
--
--   The set $A$ is *valid* (`Valid`) if for every function $w:\mathbb Z/M\mathbb Z\to\mathbb N$,
--   $$\sum_{x\in A}w(x)=|A|\ \text{ and }\ \sum_{x\in A}w(x)\,x=\sum_{x\in A}x\quad\Longrightarrow\quad w(x)=1\ \text{ for all } x\in A.$$
--
--   For an ordered pair $(b,a)$ the *helper set* (`helpers`) is
--   $$H_{ba}=\{u\in A:\ 2b+u=2c+a \text{ for some } c\in A\setminus\{b\},\ \text{where } a\in A \text{ and } b,a,c,u \text{ are pairwise distinct}\}.$$
--   Formally this is phrased through proper exchanges (`ProperRow`): $(\{u\},\{a\})$ is a pair of disjoint subsets of $A$ of equal size avoiding both $b$ and $c$, with $b+b+u=c+c+a$; unfolded, these are exactly the conditions above. Membership $b\in A$ is not part of the definition of $H_{ba}$.
--
--   **Statement.**
--   $$A \text{ valid},\quad u\in H_{ba},\quad v\in H_{ab}\quad\Longrightarrow\quad u=v .$$
--   Consequently, if both helper sets of the pair are nonempty, they are the same singleton. The reason: with $c$ and $d$ the elements witnessing $u\in H_{ba}$ and $v\in H_{ab}$, adding $2b+u=2c+a$ and $2a+v=2d+b$ gives $a+b+u+v=c+c+d+d$; if $u\ne v$, the left side is a $4$-element subset of $A$ with a repeated rival of the same length and sum, which validity forbids.
--
--   Role: this is the claim in Section 7.1 that the helper sets of the two orientations of a pair, when both nonempty, are the same singleton. It is used to show that a pair carrying a proper exchange has an empty helper set in one orientation (so the class $j=-2$ admits no proper exchange), to evaluate the helper index $j$ in (E2), and to bound $|H_{ba}|+|H_{ab}|$ in the averaged proper-mass estimate behind Proposition 7.1 ($R\le 67/256$).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCuts.shared_helper` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCuts/Helpers.lean#L88-L103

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
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

theorem shared_helper (hv : Research.Modulus.Valid A)
    (hu : u ∈ helpers A b a) (hv' : v ∈ helpers A a b) : u = v := by sorry
end
end FormalCuts

end Renneson
