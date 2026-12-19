-- Prove2me | Theorems.hex_16.hex_c0.Thm_KrennGu_universal_color_locking
-- name    : KrennGu.universal_color_locking
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:30:23.555131+00:00
-- url     : https://prove2.me/theorems/16c0a790-a21c-5ee1-a27f-1bef272fc1d8
-- title:
--   Universal colour-locking for Krenn--Gu solutions
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be an infinite field, $N\ge4$, $D\ge3$, and let $W$ solve $\mathcal E(N,D)$. Then for every vertex $u$, there are $D$ distinct neighbours $v_0,\dots,v_{D-1}$ of $u$ such that, for every colour $c$, $W_{uv_c}^{ja}=0$ whenever $a\ne c$, and $W_{uv_c}^{jc}\ne0$ for some $j$. In symbols,
--
--   $$\forall u\ \exists\,c\mapsto v_c\ \text{injective}:\quad W_{uv_c}^{ja}=0\ (a\ne c),\qquad \exists j:\ W_{uv_c}^{jc}\ne0 .$$
--
--   This gives a local normal form around every vertex.
-- source:
--   Krenn--Gu formalization notes (November 2026), THEOREM_A_UNIVERSAL_COLOR_LOCKING.md, Theorem A. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.universal_color_locking {F : Type*} [Field F] [Infinite F] {N D : ℕ} (hN : 4 ≤ N) (hD : 3 ≤ D)
    (W : WeightsN N D F) (hW : EqSystemN N D W) :
    ∀ u : Fin N, ∃ v_of : Fin D ↪ {v : Fin N // v ≠ u},
      ∀ c : Fin D,
        (∀ j a : Fin D, a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin D, W (mkEdge u (v_of c).1 j c) ≠ 0) := by sorry
