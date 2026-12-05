-- Prove2me | Theorems.hex_25.hex_ef.Thm_WeilConjectures_PoincareDuality_curve_hasTraceDuality_prime
-- name    : WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:09:06.782845+00:00
-- url     : https://prove2.me/theorems/25ef4aa2-0e2c-58c0-a808-80107000e804
-- title:
--   Poincaré duality for curves
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. For $\ell$ invertible in $K$, trace duality holds for curves (`HasTraceDuality ℓ i 1`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Poincaré Duality Theorem 1.13, p. 144 (PDF p. 160); the case of curves, proof of Lemma 1.14, pp. 146–147 (PDF pp. 162–163). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement

open WeilConjectures
open WeilConjectures.PoincareDuality
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]
include c

theorem WeilConjectures.PoincareDuality.curve_hasTraceDuality_prime (hℓ : (ℓ : K) ≠ 0) : HasTraceDuality ℓ i 1 := by sorry
