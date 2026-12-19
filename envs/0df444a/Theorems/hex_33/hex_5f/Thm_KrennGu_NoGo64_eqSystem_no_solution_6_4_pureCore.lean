-- Prove2me | Theorems.hex_33.hex_5f.Thm_KrennGu_NoGo64_eqSystem_no_solution_6_4_pureCore
-- name    : KrennGu.NoGo64.eqSystem_no_solution_6_4_pureCore
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T21:32:46.668555+00:00
-- url     : https://prove2.me/theorems/335fca59-990f-5106-a42f-9f91a8d94c4d
-- title:
--   No $(6,4)$ solution has a pure core
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be a field and take $N=6$, $D=4$. There are no solution $W$ of $\mathcal E(6,4)$, two-element colour sets $S_u$ and vertices $v_c(u)$ such that for every vertex $u$ and colour $c\notin S_u$, the vertex $v_c(u)\ne u$ is such that $uv_c(u)$ is pure of colour $c$ (its only nonzero weight is $W^{cc}$), and every other edge at $u$ has zero weight whenever its endpoint colour at $u$ is $c$. Equivalently,
--
--   $$W\text{ solves }\mathcal E(6,4)\ \Longrightarrow\ W\text{ has no pure core.}$$
--
--   The pure-core condition is an additional hypothesis; this statement alone does not rule out every solution of $\mathcal E(6,4)$.
--
--   **Relation to earlier work.** Over $\mathbb C$, the nonexistence of solutions for all even $N\ge6$ and $D\ge3$ was formalized earlier by Rishi Rajasekaran (https://github.com/rrajasek95/krenn-conjecture). The present statement has an independent proof and is not claimed as the first resolution of those cases.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_6_4_NO_GO.md, Case 1. Equation system as in arXiv:2611.26300.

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
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core

open KrennGu KrennGu.NoGo64
set_option autoImplicit false

theorem KrennGu.NoGo64.eqSystem_no_solution_6_4_pureCore {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (S : Fin 6 → Fin 6) (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (S u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False := by sorry
