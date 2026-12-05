-- Prove2me | Theorems.hex_20.hex_33.Thm_WeilConjectures_PoincareDuality_Padic_pairRat_flip_injective
-- name    : WeilConjectures.PoincareDuality.Padic.pairRat_flip_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-26T06:12:56.395438+00:00
-- url     : https://prove2.me/theorems/2033c887-38e2-5413-8679-95dcf0a3991d
-- title:
--   The pairing $H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$ induced by perfect finite-level pairings has zero right kernel
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme, $g\colon X\to X$ an endomorphism and $N\ge 0$. Write $H^i_\nu=H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$ with the reduction maps $\rho\colon H^i_{\nu+1}\to H^i_\nu$. Let
--   $$\langle\cdot,\cdot\rangle_{\nu,i}\colon H^i_\nu\times H^{N-i}_\nu\to\mathbb Q_\ell/\mathbb Z_\ell$$
--   be additive pairings which are level-compatible, $\langle\rho x,\rho y\rangle_{\nu,i}=\ell\,\langle x,y\rangle_{\nu+1,i}$ for $i\le N$, and perfect at every level: for all $\nu$ and $i\le N$ the map $y\mapsto\langle\cdot,y\rangle_{\nu,i}$ is a bijection $H^{N-i}_\nu\to\operatorname{Hom}(H^i_\nu,\mathbb Q_\ell/\mathbb Z_\ell)$.
--
--   Let $\langle\cdot,\cdot\rangle_i\colon H^i(X,\mathbb Q_\ell)\times H^{N-i}(X,\mathbb Q_\ell)\to\mathbb Q_\ell$ be the rational pairing attached to this family in `WeilConjectures_PoincareDuality_PadicPairing`: on compatible families $x=(x_\nu)$, $y=(y_\nu)$ it is the unique $b\in\mathbb Z_\ell$ with $b/\ell^{\nu+1}\equiv\langle x_\nu,y_\nu\rangle_{\nu,i}$ modulo $\mathbb Z_\ell$ for all $\nu$, extended $\mathbb Q_\ell$-bilinearly.
--
--   If $X$ has a perfect model in degrees $\le N$ compatible with $g$ (see `WeilConjectures_TraceFormula_PerfectModel`), then for every $i\le N$ the map
--   $$H^{N-i}(X,\mathbb Q_\ell)\longrightarrow\operatorname{Hom}_{\mathbb Q_\ell}\big(H^i(X,\mathbb Q_\ell),\mathbb Q_\ell\big),\qquad y\mapsto\langle\cdot,y\rangle_i$$
--   is injective.
--
--   This is one half of the non-degeneracy of the rational pairing.
--
--   **Formalization Note.** $X$ lives in `Scheme.{0}`; $N-i$ is truncated subtraction. Level compatibility is the hypothesis `HLev`, and the rational pairing is `pairRat`.
-- source:
--   E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §1, p. 149: the map induced by the pairing over $\mathbb Z_\ell$ has only torsion modules for its kernel and cokernel, whence Proposition 1.17. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_82.hex_8d.Def_WeilConjectures_PoincareDuality_PadicPairing
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel

open WeilConjectures
open WeilConjectures.PoincareDuality
open Padic
open CategoryTheory AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.TraceFormula
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable {ℓ}
variable {X : Scheme.{0}} {g : X ⟶ X} {N : ℕ}
variable (pairQ : ∀ ν i, Hfin ℓ X ν i →+ Hfin ℓ X ν (N - i) →+ QlZl ℓ)
variable {pairQ} (hlev : HLev pairQ)
variable (hperf : ∀ ν i, i ≤ N → Function.Bijective (fun y ↦ (pairQ ν i).flip y))
include hperf

theorem WeilConjectures.PoincareDuality.Padic.pairRat_flip_injective (M : PerfectModel ℓ X g N) {i : ℕ} (hi : i ≤ N) :
    Function.Injective (pairRat hlev hi).flip := by sorry
