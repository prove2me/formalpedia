-- Prove2me | Theorems.hex_2c.hex_19.Thm_WeilConjectures_ArtinApprox_Lemma512_lemma512_of_isXRegular
-- name    : WeilConjectures.ArtinApprox.Lemma512.lemma512_of_isXRegular
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T06:57:11.582266+00:00
-- url     : https://prove2.me/theorems/2c198f38-7b96-5201-8b87-ef8d03d1a876
-- title:
--   Artin's Lemma 5.12 for an $x_0$-regular divisor
-- statement:
--   `T_K K n` says: for every henselian local $K$-subalgebra $R\subseteq K[[x_1,\dots,x_n]]$ containing the $x_i$ whose maximal ideal consists of the series with zero constant term, every system $f(x,y)=0$ ($f$ polynomials over $K$) with a formal solution $\hat y$, $\hat y(0)=0$, has for every $c$ a solution in $R$ congruent to $\hat y$ modulo $(x)^c$; `T_K' K n` is the same statement without the condition $\hat y(0)=0$. Let $R\subseteq K[[x_0,\dots,x_n]]$ be a henselian local $K$-subalgebra containing the $x_i$ whose maximal ideal consists of the series with zero constant term. Assume `T_K K n` and the data of Lemma 5.12 with $g(x,\hat y)$ $x_0$-regular of order $d$. Then the conclusion of Lemma 5.12 holds.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Lemma 5.12 and its proof, (5.13)–(5.19), pp. 48–49 (Numdam PDF pp. 27–28). G. Rond, Artin approximation, J. Singul. 17 (2018), arXiv:1506.04717, Lemma 2.5, p. 17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty
import Definitions.hex_af.hex_1b.Def_WeilConjectures_ArtinApprox_FormalRegular

open WeilConjectures WeilConjectures.ArtinApprox
open IsLocalRing
open WeilConjectures.ArtinApprox.Formal
universe u
variable {K : Type u} [Field K]
local notation "𝕏" => MvPowerSeries.X

theorem WeilConjectures.ArtinApprox.Lemma512.lemma512_of_isXRegular {n : ℕ} (hT : T_K K n)
    (R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)) [hR : HenselianLocalRing R]
    (hX : ∀ i, (𝕏 i : MvPowerSeries (Fin (n + 1)) K) ∈ R)
    (hmax : ∀ x : R, x ∈ maximalIdeal R ↔
      MvPowerSeries.constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    {m r : ℕ} (g : MvPolynomial (Fin (n + 1) ⊕ Fin m) K)
    (f : Fin r → MvPolynomial (Fin (n + 1) ⊕ Fin m) K) (ŷ : Fin m → MvPowerSeries (Fin (n + 1)) K)
    {d : ℕ} (hreg : IsXRegular (MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g) d)
    (hdvd : ∀ i, MvPolynomial.aeval (Sum.elim 𝕏 ŷ) g ∣ MvPolynomial.aeval (Sum.elim 𝕏 ŷ) (f i))
    (c : ℕ) :
    ∃ yt : Fin m → R,
      (∀ i, ∃ h : R,
        MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) (f i) =
          MvPolynomial.aeval (Sum.elim 𝕏 fun j ↦ (yt j : MvPowerSeries (Fin (n + 1)) K)) g *
            (h : MvPowerSeries (Fin (n + 1)) K)) ∧
      ∀ j, (yt j : MvPowerSeries (Fin (n + 1)) K) - ŷ j ∈
        Ideal.span (Set.range (𝕏 : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) K)) ^ c := by sorry
