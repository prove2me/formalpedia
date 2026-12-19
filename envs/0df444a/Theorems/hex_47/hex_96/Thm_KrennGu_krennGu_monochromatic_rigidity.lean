-- Prove2me | Theorems.hex_47.hex_96.Thm_KrennGu_krennGu_monochromatic_rigidity
-- name    : KrennGu.krennGu_monochromatic_rigidity
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:28:03.456856+00:00
-- url     : https://prove2.me/theorems/47964a0c-f6c6-5574-82da-2b8768482da3
-- title:
--   Monochromatic rigidity of Krenn--Gu solutions at $D=N-1$
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be a field, let $N\ge4$ be even, and let $W$ solve $\mathcal E(N,N-1)$. Then there is a colour assignment $c(u,v)$, injective in $v$ for each fixed $u$, such that for all $u\ne v$
--
--   $$W_{uv}^{ab}\ne0\ \Longrightarrow\ a=b=c(u,v),\qquad W_{uv}^{c(u,v)c(u,v)}\ne0 .$$
--
--   Thus every edge is monochromatic and nonzero, and the colours form a proper $(N-1)$-edge-colouring of $K_N$.
-- source:
--   Krenn--Gu formalization notes (November 2026), PROOF_D_GE_N_MINUS_1.md, Theorem 1. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.krennGu_monochromatic_rigidity {F : Type*} [Field F] {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    (W : WeightsN N (N - 1) F) (hW : EqSystemN N (N - 1) W) :
    ∃ c : Fin N → Fin N → Fin (N - 1),
      (∀ u v : Fin N, u ≠ v → ∀ a b : Fin (N - 1), W (mkEdge u v a b) ≠ 0 → a = c u v ∧ b = c u v) ∧
      (∀ u v : Fin N, u ≠ v → W (mkEdge u v (c u v) (c u v)) ≠ 0) ∧
      (∀ u v1 v2 : Fin N, v1 ≠ u → v2 ≠ u → c u v1 = c u v2 → v1 = v2) := by sorry
