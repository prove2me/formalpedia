-- Prove2me | Theorems.hex_2c.hex_4b.Thm_Renneson_Fonollosa_minimum_modulus
-- name    : Renneson.Fonollosa.minimum_modulus
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:47.388+00:00
-- url     : https://prove2.me/theorems/2c4bfeab-caa8-597a-9950-f643ed19da22
-- title:
--   Theorem 1.1: the least modulus is $2^n-2^{\lfloor\log_2 n\rfloor}$
-- statement:
--   Fix an integer $n\ge 2$. For a natural number $M$, consider maps $f:\{0,1,\dots,n-1\}\to\mathbb{Z}/M\mathbb{Z}$ (`f : Fin n → ZMod M`), viewed as $n$ labels. Call $f$ *uniquely summing* if for every vector $w=(w_0,\dots,w_{n-1})$ of nonnegative integers
--
--   $$\sum_{i=0}^{n-1}w_i=n\quad\text{and}\quad\sum_{i=0}^{n-1}w_i\,f(i)=\sum_{i=0}^{n-1}f(i)\ \text{in}\ \mathbb{Z}/M\mathbb{Z}\quad\Longrightarrow\quad w_i=1\ \text{for all}\ i,$$
--
--   where $w_i\,f(i)$ is the $w_i$-fold sum of $f(i)$. Define the set of moduli
--
--   $$\mathcal{S}_n=\bigl\{M\in\mathbb{N} :\ M\ge 2\ \text{and some}\ f:\{0,\dots,n-1\}\to\mathbb{Z}/M\mathbb{Z}\ \text{is uniquely summing}\bigr\}.$$
--
--   **Theorem.** The number $2^n-2^{\lfloor\log_2 n\rfloor}$ is the least element of $\mathcal{S}_n$ (`IsLeast`):
--
--   $$2^n-2^{\lfloor\log_2 n\rfloor}\in\mathcal{S}_n\qquad\text{and}\qquad M\ge 2^n-2^{\lfloor\log_2 n\rfloor}\ \text{for every}\ M\in\mathcal{S}_n.$$
--
--   Here $\lfloor\log_2 n\rfloor$ is `Nat.log 2 n`, the largest $k$ with $2^k\le n$; the natural-number subtraction never truncates, since $2^{\lfloor\log_2 n\rfloor}\le n<2^n$. The statement uses no project-specific definition. The condition forces $f$ to be injective (if $f(i)=f(j)$ with $i\ne j$, move the unit weight from $i$ to $j$), so $\mathcal{S}_n$ is exactly the set of $M\ge 2$ for which $\mathbb{Z}/M\mathbb{Z}$ contains a valid $n$-element set in the sense of condition (1) of the paper. For $n=2,\dots,8$ the minimum is $2,6,12,28,60,124,248$.
--
--   Role: this is the headline result, the minimum assertion of Theorem 1.1, in the exact form described in Section 12.2. It is obtained from `least_modulus` (the same assertion for valid $n$-element subsets of $\mathbb{Z}/M\mathbb{Z}$ with $M>0$) through the equivalence `coefficient_least_iff`; `least_modulus` combines the antipodal reduction and the constructions of Section 2 with the base theorem `injective_classification` (Theorem 2.1).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Fonollosa.minimum_modulus` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/Fonollosa.lean#L58-L65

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

theorem minimum_modulus (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {M : ℕ | 2 ≤ M ∧ ∃ f : Fin n → ZMod M,
      ∀ w : Fin n → ℕ, (∑ i, w i) = n →
        (∑ i, w i • f i) = (∑ i, f i) → ∀ i, w i = 1}
      (2^n - 2^(Nat.log 2 n)) := by sorry
end Fonollosa

end Renneson
