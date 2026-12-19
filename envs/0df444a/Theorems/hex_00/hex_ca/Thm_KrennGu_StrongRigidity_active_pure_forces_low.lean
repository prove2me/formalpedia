-- Prove2me | Theorems.hex_00.hex_ca.Thm_KrennGu_StrongRigidity_active_pure_forces_low
-- name    : KrennGu.StrongRigidity.active_pure_forces_low
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:34:25.092475+00:00
-- url     : https://prove2.me/theorems/00ca4db7-f365-5894-bae4-84d7ebec12a9
-- title:
--   An active pure edge forces a low-active neighbour
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Here $D=N-2$. Local data at a vertex $u$ consist of its locked neighbours $v_c(u)$, its remaining neighbour $w(u)$ and an active set $S(u)$ with $|S(u)|\le2$, satisfying the six properties of strengthened pure-edge rigidity. An edge is pure of colour $c$ if its only nonzero weight is the one with both endpoint colours $c$.
--
--   Let $F$ be a field and $N\ge3$, and fix a weighting $W$ with local data at every vertex. Suppose $c\ne d$ both lie in $S(u)$ and $uv_c(u)$ is pure of colour $c$. Put $z=v_d(u)$. Then
--
--   $$|S(z)|\le1,\qquad w(z)=u,\qquad W_{uw(u)}^{jk}\ne0\iff(j,k)=(c,d),$$
--
--   and $W_{uz}^{cd}\ne0$, $W_{uz}^{dd}\ne0$; in particular $uz$ is not pure of any colour.
--
--   This local forcing step is used to count active pure edges. The statement takes the local data as a hypothesis and does not itself assume the matching equations.
-- source:
--   Krenn--Gu formalization notes (November 2026), work_d_n_sub_2/LOW_ACTIVE_VERTEX_LOWER_BOUND.md, active-pure-edge lemma. Equation system as in arXiv:2611.26300.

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
import Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity

open KrennGu KrennGu.StrongRigidity
set_option autoImplicit false

theorem KrennGu.StrongRigidity.active_pure_forces_low {F : Type*} [Field F] {N : ℕ} (hN : 3 ≤ N)
    (W : WeightsN N (N - 2) F) (data : ∀ u : Fin N, LocalData W u)
    (u : Fin N) (c d : Fin (N - 2)) (hcd : c ≠ d)
    (hc : c ∈ (data u).active) (hd : d ∈ (data u).active)
    (hpc : PureEdge W u ((data u).locked c).1 c) :
    let z := ((data u).locked d).1
    (data z).active.card ≤ 1 ∧ (data z).unlocked = u ∧
    (∀ j k, (j ≠ c ∨ k ≠ d) → W (mkEdge u (data u).unlocked j k) = 0) ∧
    W (mkEdge u (data u).unlocked c d) ≠ 0 ∧
    W (mkEdge u z c d) ≠ 0 ∧ W (mkEdge u z d d) ≠ 0 ∧
    ¬ ∃ e, PureEdge W u z e := by sorry
