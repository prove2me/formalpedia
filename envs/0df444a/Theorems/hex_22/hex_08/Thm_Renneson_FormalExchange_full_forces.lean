-- Prove2me | Theorems.hex_22.hex_08.Thm_Renneson_FormalExchange_full_forces
-- name    : Renneson.FormalExchange.full_forces
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.737199+00:00
-- url     : https://prove2.me/theorems/22085454-6fc8-5362-8cd9-6b2137f08fe0
-- title:
--   Helpers lie on the negative side of a full exchange avoiding $a$ (E1)
-- statement:
--   Let $M$ be any natural number and $G=\mathbb Z/M\mathbb Z$ (for $M=0$ this is $\mathbb Z$); for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a finite set that is **valid** (`Valid`): whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself).
--
--   Let $b,a\in G$ (they are not assumed to lie in $A$) and let $P,Q\subseteq G$ be finite sets forming a **full exchange** from $b$ to $a$ (`FullRow A b a P Q`): $P\subseteq A$, $Q\subseteq A$, $P\cap Q=\emptyset$, $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$.
--
--   The **helpers** of the ordered pair $(b,a)$ (`helpers A b a`) are the $u\in A$ for which some $c\in A$ with $c\neq b$ makes $2b+u=2c+a$ a proper singleton exchange (`ProperRow A b c {u} {a}`): $u,a\in A$, $u,a\notin\{b,c\}$, $u\neq a$ and $2b+u=2c+a$. Thus
--   $$H_{ba}=\{u\in A:\ 2b+u=2c+a\ \text{for some } c\in A,\ \text{where } a\in A \text{ and } b,c,u,a \text{ are pairwise distinct}\}.$$
--
--   **Theorem.** If $a\notin Q$, then
--   $$H_{ba}\subseteq Q.$$
--
--   Equivalently, every full exchange from $b$ to $a$ has $a\in Q$ or $H_{ba}\subseteq Q$. Only validity of $A$ is assumed (no injectivity of doubling, and $M$ may be $0$).
--
--   Role: this is the orientation $b\to a$ of (E1) in Section 7.1; the companion statement ($b\in P$ or $H_{ab}\subseteq P$) is obtained by reversing the pair. It is used throughout Section 7: in the list of possible classes behind (E2), in the refinement at $j=1$ of (E4), to strip the helpers from all non-endpoint rows in the mass bounds (E6)–(E7), to show that the short rows counted in (E7) are endpoint rows, and in the parent argument for (E8).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.full_forces` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Full.lean#L57-L69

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

namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

theorem full_forces (hv : Research.Modulus.Valid A) (h : FullRow A b a P Q)
    (miss : a ∉ Q) : helpers A b a ⊆ Q := by sorry
end
end FormalExchange

end Renneson
