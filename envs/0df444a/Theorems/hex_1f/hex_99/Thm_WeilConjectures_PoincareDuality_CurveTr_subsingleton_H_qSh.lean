-- Prove2me | Theorems.hex_1f.hex_99.Thm_WeilConjectures_PoincareDuality_CurveTr_subsingleton_H_qSh
-- name    : WeilConjectures.PoincareDuality.CurveTr.subsingleton_H_qSh
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:20.826272+00:00
-- url     : https://prove2.me/theorems/1f99e680-c743-57ab-9392-b2b87ec5dbce
-- title:
--   Cohomology of a curve vanishes above degree two
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $j:U\to X$ the open complement of a closed subscheme $Z$, $\ell$ a prime invertible in $K$ and $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$. $H^{q+3}(X,\mathbb Q_\ell/\mathbb Z_\ell)=0$ for all $q$.
-- source:
--   SGA 4, tome 3 (re-edition), Exposé IX (M. Artin), Corollaire 5.7, p. 28 (PDF p. 35): the cohomology of a curve over a separably closed field with ℓ-torsion coefficients vanishes in degrees > 2, and in degrees > 1 if the curve is affine. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
variable (X : Scheme.{0})
variable {K : Type} [Field K] [IsAlgClosed K] {Cb : Scheme.{0}} [IsIntegral Cb]
  (c : Cb ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  {ℓ} (hℓ : (ℓ : K) ≠ 0)
  {ζ : ℕ → K} (hζ : ∀ ν, IsPrimitiveRoot (ζ ν) (ℓ ^ (ν + 1))) (hζℓ : ∀ ν, ζ (ν + 1) ^ ℓ = ζ ν)
include c hℓ hζ

theorem WeilConjectures.PoincareDuality.CurveTr.subsingleton_H_qSh (q : ℕ) : Subsingleton ((qSh ℓ Cb).H (q + 3)) := by sorry
