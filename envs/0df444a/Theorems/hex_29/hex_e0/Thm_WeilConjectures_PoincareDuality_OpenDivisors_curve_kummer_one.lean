-- Prove2me | Theorems.hex_29.hex_e0.Thm_WeilConjectures_PoincareDuality_OpenDivisors_curve_kummer_one
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.curve_kummer_one
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:24:43.016157+00:00
-- url     : https://prove2.me/theorems/29e0778b-32f7-5f06-a4e1-2a48b85d5db5
-- title:
--   H¹ of a curve by the Kummer sequence
-- statement:
--   Here $X$ is a smooth proper integral curve over an algebraically closed field $K$, $i:Z\to X$ a closed subscheme with open complement $U$ and $j:U\to X$, $\ell$ a prime invertible in $K$, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $\mathbb Q_\ell/\mathbb Z_\ell$ the coefficient group of the trace. $H^1(X,\Lambda_\nu)$ is isomorphic to the kernel of the divisor map on units of the function field modulo $\ell^{\nu+1}$-th powers.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.OpenDivisors
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

theorem WeilConjectures.PoincareDuality.OpenDivisors.curve_kummer_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nonempty (Hfin ℓ X ν 1 ≃+ (mapMod (ℓ ^ (ν + 1)) (unitDivHom c)).ker) := by sorry
