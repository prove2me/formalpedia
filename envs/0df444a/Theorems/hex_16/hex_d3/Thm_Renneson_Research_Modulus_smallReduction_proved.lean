-- Prove2me | Theorems.hex_16.hex_d3.Thm_Renneson_Research_Modulus_smallReduction_proved
-- name    : Renneson.Research.Modulus.smallReduction_proved
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T19:30:04.194043+00:00
-- url     : https://prove2.me/theorems/16d35a9e-d349-577a-afc4-26f31ea0ef79
-- title:
--   The small-case inputs of the reduction
-- statement:
--   For a natural number $n$ let $\theta(n)=2^n-2^{\lfloor\log_2 n\rfloor}$ (`threshold n`). A finite set $A\subseteq\mathbb{Z}/N\mathbb{Z}$ with $n=|A|$ elements is *valid* (`Valid`) if for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sum_{a\in A}a$ one has $m(a)=1$ for all $a\in A$ (here $m(a)\,a$ is the $m(a)$-fold sum); that is, $A$ itself is the only multiset of $n$ elements of $A$ with the sum of $A$. For $m\ge 1$, `foldMap m` $:\mathbb{Z}/2m\mathbb{Z}\to\mathbb{Z}/m\mathbb{Z}$ is the canonical reduction ring homomorphism. Doubling is *injective* on $A$ (`DoubleInj A`) if $x+x=y+y$ with $x,y\in A$ forces $x=y$. The set $A$ has *binary form* (`BinaryForm A`) if there is $j<n$ with $N+2^j=2^n$, $2^j\le n$ and $A\sim B_n$, where $B_n=\{2^i : 0\le i<n\}$ read in the ambient group (`binaryCoins n N`).
--
--   **Theorem** (`SmallReduction`). Both of the following hold.
--
--   1. For every $N>0$ and every valid $A\subseteq\mathbb{Z}/N\mathbb{Z}$ with $2\le |A|\le 5$ and $N<2^{|A|}$, one has $\theta(|A|)\le N$.
--   2. For every $m$ with $0<m<32$ and every valid $A\subseteq\mathbb{Z}/2m\mathbb{Z}$ with $|A|=6$ on which doubling is not injective, the projection $\{\mathrm{foldMap}_m(a) : a\in A\}\subseteq\mathbb{Z}/m\mathbb{Z}$ has binary form.
--
--   Both parts are finite computations. The proof combines the exhaustive small-size certificates (`Small.three_labels`, `four_labels`, `five_labels_*`, `fifth_*`), checked by kernel evaluation.
--
--   Role: Sections 2 and 3. Part 1 is the lower bound for sizes two to five. Part 2 is the size-six base of the lifting induction: it covers every even modulus $2m<2^6$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.smallReduction_proved` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/Boundary.lean#L114-L117

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03

namespace Renneson

namespace Research.Modulus
open Finset

namespace Small

variable {N k a c m : ℕ}

end Small

theorem smallReduction_proved : SmallReduction := by sorry
end Research.Modulus

end Renneson
