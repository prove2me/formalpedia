-- Prove2me | Theorems.hex_1f.hex_82.Thm_KrennGu_case_ab_dichotomy_d_eq_n_sub_3
-- name    : KrennGu.case_ab_dichotomy_d_eq_n_sub_3
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-18T20:32:27.313999+00:00
-- url     : https://prove2.me/theorems/1f82138a-be5d-5ea2-a66b-6fb3fc801c5e
-- title:
--   Local structure of Krenn--Gu solutions at $D=N-3$
-- statement:
--   Let $N$ be the number of vertices and $D$ the number of colours. A weighting $W$ assigns to every edge $\{u,v\}$ of $K_N$ and every pair of endpoint colours $(a,b)$ a scalar $W_{uv}^{ab}\in F$, with $W_{uv}^{ab}=W_{vu}^{ba}$. The Krenn--Gu equation system $\mathcal E(N,D)$ requires, for every vertex colouring $\iota:V\to\{0,\dots,D-1\}$,
--
--   $$\sum_{P\in\mathrm{PM}(K_N)}\ \prod_{\{u,v\}\in P}W_{uv}^{\iota(u)\iota(v)}=\begin{cases}1&\iota\text{ constant},\\0&\text{otherwise.}\end{cases}$$
--
--   Let $F$ be an infinite field, $N\ge6$, $D=N-3$, and let $W$ solve $\mathcal E(N,D)$. For every vertex $u$, there are $D$ distinct neighbours $v_0,\dots,v_{D-1}$ of $u$ such that, for every colour $c$, $W_{uv_c}^{ja}=0$ whenever $a\ne c$, and $W_{uv_c}^{jc}\ne0$ for some $j$. The two remaining neighbours $w_1\ne w_2$ satisfy at least one of the following.
--
--   1. All weights on $uw_1$ vanish, or all weights on $uw_2$ vanish.
--   2. There are vectors $\mu,\alpha,\beta$ with
--   $$W_{uw_1}^{jk}=\mu_j\alpha_k,\qquad W_{uw_2}^{jk}=-\mu_j\beta_k,$$
--   and $uv_c$ is pure of colour $c$ whenever neither $\alpha$ nor $\beta$ has support exactly $\{c\}$.
--   3. For every vertex colouring $\iota$ with $\iota(v_s)\ne s$ for all $s$, the perfect-matching sums over $V\setminus\{u,w_1\}$ and $V\setminus\{u,w_2\}$ both vanish.
--
--   The alternatives need not be mutually exclusive.
-- source:
--   Krenn--Gu formalization notes (November 2026), THEOREM_C_CASE_AB_63.md, Theorem C. Equation system as in arXiv:2611.26300.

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

theorem KrennGu.case_ab_dichotomy_d_eq_n_sub_3 {F : Type*} [Field F] [Infinite F] {N : ℕ} (hN : 6 ≤ N)
    (W : WeightsN N (N - 3) F) (hW : EqSystemN N (N - 3) W) :
    ∀ u : Fin N, ∃ (v_of : Fin (N - 3) ↪ {v : Fin N // v ≠ u})
      (w₁ w₂ : Fin N) (_hw₁ : w₁ ≠ u) (_hw₂ : w₂ ≠ u) (_hw12 : w₁ ≠ w₂)
      (_hd1 : ∀ c, (v_of c).1 ≠ w₁) (_hd2 : ∀ c, (v_of c).1 ≠ w₂),
      (∀ c : Fin (N - 3), (∀ j a : Fin (N - 3), a ≠ c → W (mkEdge u (v_of c).1 j a) = 0) ∧
        (∃ j : Fin (N - 3), W (mkEdge u (v_of c).1 j c) ≠ 0)) ∧
      (
        -- Case A0: one unlocked edge vanishes identically
        ((∀ j k : Fin (N - 3), W (mkEdge u w₁ j k) = 0) ∨
         (∀ j k : Fin (N - 3), W (mkEdge u w₂ j k) = 0))
        ∨
        -- Case A1: both unlocked edges are rank-1 with shared column vector μ, forcing pure locked edges!
        (∃ μ a₁ a₂ : Fin (N - 3) → F,
          (∀ j k : Fin (N - 3), W (mkEdge u w₁ j k) = μ j * a₁ k) ∧
          (∀ j k : Fin (N - 3), W (mkEdge u w₂ j k) = -(μ j * a₂ k)) ∧
          (∀ c : Fin (N - 3),
            (¬ (a₁ c ≠ 0 ∧ ∀ a, a ≠ c → a₁ a = 0)) →
            (¬ (a₂ c ≠ 0 ∧ ∀ a, a ≠ c → a₂ a = 0)) →
            (∀ j a : Fin (N - 3), (j ≠ c ∨ a ≠ c) → W (mkEdge u (v_of c).1 j a) = 0) ∧
            W (mkEdge u (v_of c).1 c c) ≠ 0))
        ∨
        -- Case B: double derangement annihilation on V \ {u, w₁} and V \ {u, w₂}
        (∀ (ι : Fin N → Fin (N - 3)), (∀ s : Fin (N - 3), ι (v_of s).1 ≠ s) →
          pmSumList W ι (((List.finRange N).erase u).erase w₁) = 0 ∧
          pmSumList W ι (((List.finRange N).erase u).erase w₂) = 0)
      ) := by sorry
