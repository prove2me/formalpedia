-- Prove2me | Theorems.hex_15.hex_57.Thm_Renneson_Research_Modulus_SignedRows_Fixed_gain_one
-- name    : Renneson.Research.Modulus.SignedRows.Fixed.gain_one
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:58.642525+00:00
-- url     : https://prove2.me/theorems/1557a6eb-fe8f-5fd1-aeab-4a7499432c97
-- title:
--   Rows of gain one at a fixed displacement have mass at most $9/32$
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`), $A\subseteq\mathbb{Z}/N\mathbb{Z}$ a finite set, $\iota$ an index type, $P,Q:\iota\to$ finite subsets of $\mathbb{Z}/N\mathbb{Z}$, and $z\in\mathbb{Z}/N\mathbb{Z}$. Index $i$ stands for the signed row $P_i-Q_i$, and $\sigma(X)=\sum_{x\in X}x$. Let $s\subseteq\iota$ be finite. The mass of a row of sizes $(p,q)$ is the rational number $2^{-p-q}$ (`mass p q`). Assume:
--
--   - `Fixed A s P Q z`: for every $i\in s$, $P_i\subseteq A$, $Q_i\subseteq A$, $P_i\cap Q_i=\emptyset$ and $\sigma(P_i)-\sigma(Q_i)=z$ (the displacement, `disp`); moreover $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in s$ implies $i=j$. Thus $s$ indexes distinct signed rows on $A$ with common displacement $z$;
--   - `Board A`: doubling is injective on $A$ ($x+x=y+y$ with $x,y\in A$ implies $x=y$), and $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   - every row has gain one with a nonempty negative side: $|P_i|=|Q_i|+1$ and $|Q_i|\ge 1$ for all $i\in s$.
--
--   **Theorem.**
--
--   $$\sum_{i\in s}2^{-|P_i|-|Q_i|}\le\frac{9}{32}.$$
--
--   No assumption on $z$ is made.
--
--   Role: Lemma 4.1(ii), proved in Section 4.6 by cases on the number of rows of sizes $(2,1)$: two, one or none. The bound is used in Section 7 (estimate (E6) for $j=1$: "use the gain-one bound $9/32$ after stripping") and in the domain arguments of Section 6.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.Fixed.gain_one` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Gain.lean#L163-L220

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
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

namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z z' : ZMod N}

theorem Fixed.gain_one (h : Fixed A s P Q z) (board : Board A)
    (gain : ∀ i ∈ s, (P i).card = (Q i).card + 1)
    (pos : ∀ i ∈ s, 1 ≤ (Q i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 9/32 := by sorry
end
end Research.Modulus.SignedRows

end Renneson
