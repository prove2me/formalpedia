-- Prove2me | Theorems.hex_0d.hex_21.Thm_KrennGu_eqSystem_no_solution_even_ge6_d_ge_n_sub_1
-- name    : KrennGu.eqSystem_no_solution_even_ge6_d_ge_n_sub_1
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:29:05.537807+00:00
-- url     : https://prove2.me/theorems/0d215330-4916-5de7-9a7a-b11db1e25968
-- title:
--   No Krenn--Gu solutions for even $N\ge6$ and $D\ge N-1$
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   For every field $F$, every even $N\ge6$ and every $D\ge N-1$,
--
--   $$\mathcal E(N,D)\ \text{has no solution over }F.$$
--
--   This includes complex weights.
--
--   **Relation to earlier work.** Over $\mathbb C$, the nonexistence of solutions for all even $N\ge6$ and $D\ge3$ was formalized earlier by Rishi Rajasekaran (https://github.com/rrajasek95/krenn-conjecture). The present statement has an independent proof and is not claimed as the first resolution of those cases.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_D_GE_N_MINUS_1.md, Corollary 2. Equation system as in arXiv:2611.26300.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem

open KrennGu
open scoped BigOperators
set_option autoImplicit false

theorem KrennGu.eqSystem_no_solution_even_ge6_d_ge_n_sub_1 {F : Type*} [Field F] :
    ∀ N D : ℕ, N ≥ 6 → Even N → D ≥ N - 1 → ¬ ∃ W : WeightsN N D F, EqSystemN N D W := by sorry
