-- Prove2me | Theorems.hex_13.hex_63.Thm_WeilConjectures_ArtinApprox_Tougeron_tougeron_subalgebra
-- name    : WeilConjectures.ArtinApprox.Tougeron.tougeron_subalgebra
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:39.49174+00:00
-- url     : https://prove2.me/theorems/1363a934-99ad-5098-a751-1eb9c5ce6695
-- title:
--   Tougeron's lemma in a henselian subalgebra of $K[[x]]$
-- statement:
--   Let $R\subseteq K[[x_1,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term, $f_1,\dots,f_h\in K[x,y]$, a choice of $h$ columns among the $y$, $c\neq0$ and $y_0\in R^m$ with $f(x,y_0)=\delta(x,y_0)^2e_i$, $e_i\in R\cap(x)^c$. There is $y\in R^m$ with $f(x,y)=0$, $y_j-y_{0,j}=\delta(x,y_0)e'_j$ with $e'_j\in R\cap(x)^c$, and $y_j=y_{0,j}$ outside the chosen columns.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemmas 5.10 and 5.11 (Tougeron), pp. 47–48 (Numdam PDF pp. 26–27). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Proposition 2.6 (Tougeron implicit function theorem), p. 18. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open MvPolynomial IsLocalRing
universe u

theorem WeilConjectures.ArtinApprox.Tougeron.tougeron_subalgebra {K : Type*} [Field K] {n m h : ℕ}
    (R : Subalgebra K (MvPowerSeries (Fin n) K)) [HenselianLocalRing R]
    (hX : ∀ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin n) K) = 0)
    (f : Fin h → MvPolynomial (Fin n ⊕ Fin m) K) (col : Fin h → Fin m) (c : ℕ) (hc : c ≠ 0)
    (y₀ : Fin m → R)
    (hf : ∀ i, ∃ e : R, (e : MvPowerSeries (Fin n) K) ∈
        Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c ∧
      aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K)) (f i) =
        aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K))
          (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det ^ 2 * e) :
    ∃ y : Fin m → R,
      (∀ i, aeval (Sum.elim MvPowerSeries.X fun j ↦ (y j : MvPowerSeries (Fin n) K)) (f i) = 0) ∧
      (∀ j, ∃ e : R, (e : MvPowerSeries (Fin n) K) ∈
          Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K)) ^ c ∧
        (y j : MvPowerSeries (Fin n) K) - y₀ j =
          aeval (Sum.elim MvPowerSeries.X fun j ↦ (y₀ j : MvPowerSeries (Fin n) K))
            (Matrix.of fun i k ↦ pderiv (Sum.inr (col k)) (f i)).det * e) ∧
      ∀ j, j ∉ Set.range col → y j = y₀ j := by sorry
