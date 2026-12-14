-- Prove2me | Theorems.hex_33.hex_29.Thm_Renneson_FormalLayers_case29
-- name    : Renneson.FormalLayers.case29
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:56.231187+00:00
-- url     : https://prove2.me/theorems/3329c33b-3192-5b64-a3ca-1d81edcbc2cd
-- title:
--   No feasible certificate system at size $n=29$
-- statement:
--   Fix $n = 29$. Section 9 of the proof attaches to each size $n$ with $6 \le n \le 99$ an explicit finite system $\mathcal S_n$ of linear equalities and inequalities with rational coefficients. Its real variables are indexed by the finite type `Var`: the pair-class fractions $p_{m,j}$, the mass variables $x_{m,j,t,r}$, the exchange totals $R_{t,r}$, the triangle count $T$, the length-layer variables $U_s$, $v_{s,x}$, $Z_{s,x,y}$, and the cut variables $q_k$. Its rows are the profile constraints (E2)–(E12), the layer constraints (L1)–(L6) together with the pivot bounds of Section 9, and the complementary-cut constraints. In Lean, $\mathcal S_n$ is `FormalLayers.matrix n`. The predicate `Profile n x` states that every coordinate of $x$ lies in $[0,1]$ and that $x$ satisfies every row of $\mathcal S_n$.
--
--   The theorem states that $\mathcal S_{29}$ is infeasible:
--
--   $$\forall\, x : \mathrm{Var} \to \mathbb R,\qquad \neg\,\mathrm{Profile}(29,\, x).$$
--
--   The proof is an exact certificate. An explicit integer combination of the rows, with nonnegative weights on the inequalities, has a strictly positive lower bound over the unit box. This contradicts the combined row. The weights are stored as a compressed tape, and the kernel evaluates the bound by `decide +kernel`.
--
--   Role: a minimal counterexample of size $n$ in Section 9 would produce a feasible point of $\mathcal S_n$. This statement and its siblings for the other sizes $6 \le n \le 99$ rule out every such size. Section 8 handles $n \ge 100$ analytically.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalLayers.case29` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalLayers/Cases20to34.lean#L156-L157

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalLayers

set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem case29 : ∀ x, ¬Profile 29 x := by sorry
end FormalLayers

end Renneson
