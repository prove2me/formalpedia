-- Prove2me | Theorems.hex_45.hex_cc.Thm_Renneson_Research_Modulus_SignedRows_Fixed_balanced_large
-- name    : Renneson.Research.Modulus.SignedRows.Fixed.balanced_large
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.857183+00:00
-- url     : https://prove2.me/theorems/45cc7531-88a5-5cff-a86c-810d96c92560
-- title:
--   Balanced rows of rank at least three have mass at most $2555/9792$
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`), $A\subseteq\mathbb{Z}/N\mathbb{Z}$ a finite set, $\iota$ an index type, $P,Q:\iota\to$ finite subsets of $\mathbb{Z}/N\mathbb{Z}$, and $z\in\mathbb{Z}/N\mathbb{Z}$. Index $i$ stands for the signed row $P_i-Q_i$, and $\sigma(X)=\sum_{x\in X}x$. Let $s\subseteq\iota$ be finite. The mass of a row of sizes $(p,q)$ is the rational number $2^{-p-q}$ (`mass p q`). Assume:
--
--   - `Fixed A s P Q z`: for every $i\in s$, $P_i\subseteq A$, $Q_i\subseteq A$, $P_i\cap Q_i=\emptyset$ and $\sigma(P_i)-\sigma(Q_i)=z$ (the displacement, `disp`); moreover $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in s$ implies $i=j$. Thus $s$ indexes distinct signed rows on $A$ with common displacement $z$;
--   - `Board A`: doubling is injective on $A$ ($x+x=y+y$ with $x,y\in A$ implies $x=y$), and $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   - every row is balanced of rank at least three: $|P_i|=|Q_i|\ge 3$ for all $i\in s$.
--
--   **Theorem.**
--
--   $$\sum_{i\in s}2^{-|P_i|-|Q_i|}\le\frac{2555}{9792}.$$
--
--   No assumption $z\ne 0$ is made.
--
--   Role: this is the bound (S2) of Lemma 4.1(i) in the case $m_1=m_2=0$ (no rows of rank one or two), proved in Section 4.3 by weighting rank-three and rank-four images with $w=210/949$. It is consumed by `Fixed.balanced_small`, the bound $F\le B=67/256$ for balanced rows of rank at least two. That bound feeds the exchange estimate (E5) and Proposition 7.1.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.Fixed.balanced_large` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Large.lean#L39-L97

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
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

set_option maxHeartbeats 800000 in
theorem Fixed.balanced_large (h : Fixed A s P Q z) (board : Board A)
    (bal : ∀ i ∈ s, (P i).card = (Q i).card) (large : ∀ i ∈ s, 3 ≤ (P i).card) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ 2555/9792 := by sorry
end
end Research.Modulus.SignedRows

end Renneson
