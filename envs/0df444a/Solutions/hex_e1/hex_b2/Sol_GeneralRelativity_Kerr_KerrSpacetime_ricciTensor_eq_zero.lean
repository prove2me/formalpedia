-- Prove2me | solution 1 for GeneralRelativity.Kerr.KerrSpacetime.ricciTensor_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T04:47:19.75329+00:00
-- url     : https://prove2.me/submissions/aa81c2dc-f46e-4e9d-9a33-168cb5451ea1

import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_10.hex_12.Def_PhyslibKerrCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate partial derivatives

Coordinate-axis partial derivatives `coordDeriv μ f x` on `Fin n → ℝ`, with algebraic and
regularity API and Schwarz mixed-derivative symmetry.

## i. Overview

On a coordinate chart `Fin n → ℝ`, `CoordinateCurvature.coordDeriv μ f x` differentiates the
single-variable slice `s ↦ f (Function.update x μ s)` at `x μ`. This module supplies linearity,
quotient rule, neighborhood congruence, `C²` differentiability, and Schwarz symmetry.

## ii. Key results

- `CoordinateCurvature.coordDeriv` : coordinate partial derivative `∂_μ f(x)`.
- `CoordinateCurvature.coordDeriv_eq_fderiv` : directional Fréchet-derivative form.
- `CoordinateCurvature.coordDeriv_comm` : Schwarz mixed-derivative symmetry.
- `CoordinateCurvature.contDiffAt_coordDeriv`, `CoordinateCurvature.coordDeriv_differentiableAt` :
  regularity of coordinate derivatives.

## iii. Table of contents

- A. Coordinate partial derivatives and derivative API

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=57). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Coordinate partial derivatives and derivative API

Coordinate partial derivatives along basis axes `μ : Fin n` evaluate directional derivatives
`∂_μ f(x)` and preserve `C²` regularity and mixed-derivative symmetry.

-/



/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
private lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d :=
  h.deriv

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
private lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  simp [coordDeriv, funext h]





/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
private lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x := by
  have hcont : Continuous (fun s : ℝ => Function.update x μ s) := by
    rw [continuous_pi_iff]
    intro k
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update, hk, ↓reduceDIte]; exact continuous_const
  have htend : Filter.Tendsto (fun s : ℝ => Function.update x μ s) (nhds (x μ)) (nhds x) := by
    convert hcont.continuousAt.tendsto using 1
    simp [Function.update_eq_self]
  exact (hfg.comp_tendsto htend).deriv_eq











/-- Linearity of `coordDeriv` over finite `Fin m` sums of differentiable slices. -/
private lemma coordDeriv_sum {n m : ℕ} (μ : Fin n) (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ k, DifferentiableAt ℝ (fun s => F k (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => ∑ k : Fin m, F k y) x = ∑ k : Fin m, coordDeriv μ (F k) x := by
  have hs : (fun s => ∑ k : Fin m, F k (Function.update x μ s))
      = ∑ k : Fin m, fun s => F k (Function.update x μ s) := by
    funext s; simp only [Finset.sum_apply]
  simp only [coordDeriv, hs]
  exact deriv_sum fun k _ => hF k











end CoordinateCurvature

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate metrics

Coordinate-chart metric fields, their pointwise `MetricTensor` restrictions, and the chart-level
connection and curvature operators.

## i. Overview

A `CoordinateMetric n` collects a coordinate-dependent symmetric metric field `g_{ij}(x)`, its
inverse `g^{ij}(x)`, and the regular chart domain on which the two are two-sided inverses. At a
point of that domain `CoordinateMetric.metricTensor` restricts the field to a pointwise
`MetricTensor n`. On the chart, `CoordinateMetric.christoffel` assembles the Levi-Civita symbols
from the field and its inverse, `CoordinateMetric.geodesicAccel` gives the geodesic acceleration,
and `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
and `CoordinateMetric.einsteinTensor` evaluate the curvature componentwise.

## ii. Key results

- `CoordinateMetric`, `CoordinateMetric.metricTensor` : coordinate metric field with its regular
  domain and pointwise `MetricTensor` restriction.
- `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`, `CoordinateMetric.IsGeodesic`,
  `CoordinateMetric.isGeodesic_iff` : chart connection and geodesic motion.
- `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
  `CoordinateMetric.einsteinTensor` : Levi-Civita curvature of a coordinate metric.

## iii. Table of contents

- A. Coordinate metrics and pointwise restrictions
- B. Connection, geodesics, and curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/


namespace GeneralRelativity

/-!

## A. Coordinate metrics and pointwise restrictions

A coordinate metric field carries its own regularity domain, so pointwise `MetricTensor`s — and
with them the inverse-metric contractions — exist exactly at the chart points where `g` and
`ginv` are two-sided inverses.

-/









/-!

## B. Connection, geodesics, and curvature

The Levi-Civita connection is assembled from the metric field and its explicit inverse;
contracting the derivatives of the symbols gives the Riemann, Ricci, scalar, and Einstein tensors
componentwise, and the same symbols give the affine geodesic equation of the chart.

-/



/-- The Christoffel symbol of a coordinate metric is the Christoffel symbol of its metric field
and its inverse. -/
@[simp] private lemma CoordinateMetric.christoffel_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = CoordinateCurvature.christoffel C.g C.ginv x k i j := rfl













/-- The Ricci tensor of a coordinate metric is the Ricci tensor of its metric field and its
inverse. -/
@[simp] private lemma CoordinateMetric.ricciTensor_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (σ ν : Fin n) :
    C.ricciTensor x σ ν = CoordinateCurvature.ricciTensor C.g C.ginv x σ ν := rfl









end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Kerr black hole spacetime

The rotating vacuum Boyer–Lindquist metric, event horizons, ergosphere, and ZAMO frame-dragging
on `KerrSpacetime`.

## i. Overview

This module defines the Boyer–Lindquist Kerr metric `KerrSpacetime.metric` of a spin-`a` mass-`M`
black hole together with its analytical inverse `KerrSpacetime.metricInv`, and certifies them as a
`MetricTensor 4` at each point and as a `CoordinateMetric 4` on the chart away from the ring
singularity `Σ = 0`, horizons `Δ = 0`, and polar axis `sin θ = 0`, and establishes the basic causal
and rotational properties of the Kerr geometry: outer/inner event horizons `r±`, extremal
coalescence `a² = M²`, stationary-limit surface (ergosphere) `g₀₀ = 0`, zero-angular-momentum
observer (ZAMO) frame-dragging angular velocity `ω = -g_{tφ}/g_{φφ}`, and reduction to Schwarzschild
at `a = 0`.

## ii. Key results

- `KerrSpacetime`, `KerrSpacetime.sigma`, `KerrSpacetime.delta`, `KerrSpacetime.axialFactor` :
  Kerr spacetime structure and Boyer–Lindquist auxiliary functions `Σ`, `Δ`, and `axialFactor`.
- `KerrSpacetime.metric`, `KerrSpacetime.metricInv`, `KerrSpacetime.metricTensor`,
  `KerrSpacetime.toCoordinateMetric` : Kerr metric, its inverse, and the coordinate metric on the
  regular chart.
- `KerrSpacetime.horizonPlus`, `KerrSpacetime.horizonMinus`, `KerrSpacetime.delta_horizonPlus`,
  `KerrSpacetime.extremal` : event horizons `r±`.
- `KerrSpacetime.ergosphereRadius`, `KerrSpacetime.metric_00_ergosphere` : stationary-limit
  surface `g₀₀ = 0`.
- `KerrSpacetime.frameDraggingOmega`, `KerrSpacetime.frameDraggingOmega_horizonPlus` : ZAMO frame
  dragging and horizon speed.
- `KerrSpacetime.metric_zero_spin` : Schwarzschild reduction `a = 0`.

## iii. Table of contents

- A. Boyer–Lindquist metric functions and inverse
- B. Event horizons, ergosphere, and frame dragging
- C. Schwarzschild limit

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=187). [ref: Carroll1997]
* S. Chandrasekhar, *The Mathematical Theory of Black Holes* (1983), Ch. 6. [ref: Chandrasekhar1983]
-/


namespace GeneralRelativity

namespace Kerr

/-!

## A. Boyer–Lindquist metric functions and inverse

In Boyer–Lindquist coordinates `(t, r, θ, φ)`, a rotating uncharged black hole of mass `M` and spin
`a` is governed by the auxiliary polynomials `Σ = r² + a² cos²θ`, `Δ = r² - 2Mr + a²`, and
`A = (r² + a²)² - a² Δ sin²θ`.

-/



namespace KerrSpacetime

























/-- The covariant field of `K.toCoordinateMetric` is `K.metric`. -/
@[simp] private lemma toCoordinateMetric_g (K : KerrSpacetime) :
    K.toCoordinateMetric.g = K.metric := rfl

/-- The inverse field of `K.toCoordinateMetric` is `K.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (K : KerrSpacetime) :
    K.toCoordinateMetric.ginv = K.metricInv := rfl

/-!

## B. Event horizons, ergosphere, and frame dragging

Because the rotating spacetime admits distinct horizon (`Δ = 0`) and static-limit (`g_{tt} = 0`)
surfaces, observers inside the ergosphere are dragged in the direction of the black hole spin.

-/





















/-!

## C. Schwarzschild limit

Setting the spin parameter `a = 0` extinguishes frame dragging and reduces every component of the
Boyer–Lindquist metric to the static exterior Schwarzschild metric.

-/



end KerrSpacetime

end Kerr

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Boyer–Lindquist Kerr metric partial derivatives

Analytical coordinate partial derivatives `KerrSpacetime.metricCoordDeriv` of the Boyer–Lindquist
metric along `(t, r, θ, φ)` and verification against `coordDeriv`.

## i. Overview

Because the Boyer–Lindquist Kerr metric is stationary (`∂_t g = 0`) and axisymmetric
(`∂_φ g = 0`), only its radial (`∂_r`) and polar (`∂_θ`) partial derivatives are non-zero. This
module defines the closed-form derivative table `KerrSpacetime.metricCoordDeriv`, differentiates
the auxiliary Boyer–Lindquist functions `Σ`, `Δ`, and `axialFactor`, and verifies all 64 partial
derivatives `coordDeriv μ (fun y => K.metric y i j) x = K.metricCoordDeriv μ x i j`.

## ii. Key results

- `KerrSpacetime.metricCoordDeriv` : closed-form Boyer–Lindquist metric partial derivatives.
- `KerrSpacetime.hasDerivAt_sigma_r`, `KerrSpacetime.hasDerivAt_sigma_theta`,
  `KerrSpacetime.hasDerivAt_delta_r` : derivatives of `Σ` and `Δ`.
- `KerrSpacetime.pd_metric_eq` : agreement of `coordDeriv` with `KerrSpacetime.metricCoordDeriv`
  across all 64 components.

## iii. Table of contents

- A. Partial derivatives of the Kerr metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=187). [ref: Carroll1997]
* S. Chandrasekhar, *The Mathematical Theory of Black Holes* (1983), Ch. 6. [ref: Chandrasekhar1983]
-/


namespace GeneralRelativity

namespace Kerr

open CoordinateCurvature

namespace KerrSpacetime

/-!

## A. Partial derivatives of the Kerr metric

Differentiating the stationary, axisymmetric Boyer–Lindquist metric components isolates the `r`
and `θ` derivatives of `Σ`, `Δ`, and `axialFactor` from the Christoffel inverse-metric sum.

-/



/-- Radial derivative of Boyer–Lindquist `Σ = r² + a² cos² θ`: `∂_r Σ = 2 r`. -/
private lemma hasDerivAt_sigma_r (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun s => K.sigma s θ) (2 * r) r :=
  ((hasDerivAt_pow 2 r).add_const (K.a ^ 2 * Real.cos θ ^ 2)).congr_deriv (by ring)

/-- Angular derivative of Boyer–Lindquist `Σ = r² + a² cos² θ`:
`∂_θ Σ = -2 a² cos θ sin θ`. -/
private lemma hasDerivAt_sigma_theta (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun t => K.sigma r t) (-2 * K.a ^ 2 * Real.cos θ * Real.sin θ) θ :=
  ((((hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).const_mul
    (K.a ^ 2)).const_add (r ^ 2)).congr_deriv (by ring)

/-- Radial derivative of Boyer–Lindquist `Δ = r² - 2 M r + a²`: `∂_r Δ = 2 r - 2 M`. -/
private lemma hasDerivAt_delta_r (K : KerrSpacetime) (r : ℝ) :
    HasDerivAt K.delta (2 * r - 2 * K.M) r := by
  have h1 := ((hasDerivAt_pow 2 r).fun_sub
    ((hasDerivAt_const r (2 * K.M)).fun_mul (hasDerivAt_id r))).fun_add
      (hasDerivAt_const r (K.a ^ 2))
  exact h1.congr_deriv (by ring)

private lemma hasDerivAt_axialFactor_r (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun s => K.axialFactor s θ)
      (4 * r * (r ^ 2 + K.a ^ 2) - K.a ^ 2 * (2 * r - 2 * K.M) * Real.sin θ ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s ^ 2 + K.a ^ 2) ^ 2)
      (2 * (r ^ 2 + K.a ^ 2) * (2 * r)) r :=
    (((hasDerivAt_pow 2 r).add_const (K.a ^ 2)).pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => K.a ^ 2 * K.delta s * Real.sin θ ^ 2)
      (K.a ^ 2 * (2 * r - 2 * K.M) * Real.sin θ ^ 2) r :=
    (((K.hasDerivAt_delta_r r).const_mul (K.a ^ 2)).mul_const (Real.sin θ ^ 2)).congr_deriv
      (by ring)
  exact (h1.fun_sub h2).congr_deriv (by ring)

private lemma hasDerivAt_axialFactor_theta (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun t => K.axialFactor r t)
      (-2 * K.a ^ 2 * K.delta r * Real.sin θ * Real.cos θ) θ :=
  ((hasDerivAt_const θ ((r ^ 2 + K.a ^ 2) ^ 2)).fun_sub
    (((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).const_mul
      (K.a ^ 2 * K.delta r))).congr_deriv (by ring)

private lemma metricDeriv_r_00 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.metric y 0 0) x = K.metricCoordDeriv 1 x 0 0 := by
  have hfun : (fun s => K.metric (Function.update x 1 s) 0 0)
      = fun s => -(1 - 2 * K.M * s / K.sigma s (x 2)) := by funext s; simp [metric]
  have hm : HasDerivAt (fun s : ℝ => 2 * K.M * s) (2 * K.M) (x 1) :=
    ((hasDerivAt_const (x 1) (2 * K.M)).fun_mul (hasDerivAt_id (x 1))).congr_deriv (by ring)
  have hq := hm.fun_div (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  have hd := ((hasDerivAt_const (x 1) 1).fun_sub hq).fun_neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp only [metricCoordDeriv, sigma, Fin.isValue, and_self, ↓reduceIte]
  field_simp [hsig]; ring

private lemma metricDeriv_r_03 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.metric y 0 3) x = K.metricCoordDeriv 1 x 0 3 := by
  have hfun : (fun s => K.metric (Function.update x 1 s) 0 3)
      = fun s => -(2 * K.M * K.a * s * Real.sin (x 2) ^ 2 / K.sigma s (x 2)) := by
    funext s; simp [metric]
  have hm : HasDerivAt (fun s : ℝ => 2 * K.M * K.a * s * Real.sin (x 2) ^ 2)
      (2 * K.M * K.a * Real.sin (x 2) ^ 2) (x 1) :=
    ((((hasDerivAt_const (x 1) (2 * K.M * K.a)).fun_mul (hasDerivAt_id (x 1))).mul_const
      (Real.sin (x 2) ^ 2))).congr_deriv (by ring)
  have hq := (hm.fun_div (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig).fun_neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hq)]
  simp only [metricCoordDeriv, sigma, Fin.isValue, Fin.reduceEq, and_false, and_true, or_false,
    ↓reduceIte]
  field_simp [hsig]; ring

private lemma metricDeriv_r_11 (K : KerrSpacetime) (x : Fin 4 → ℝ) (hdel : K.delta (x 1) ≠ 0) :
    coordDeriv 1 (fun y => K.metric y 1 1) x = K.metricCoordDeriv 1 x 1 1 := by
  have hfun : (fun s => K.metric (Function.update x 1 s) 1 1)
      = fun s => K.sigma s (x 2) / K.delta s := by funext s; simp [metric]
  have hd := (K.hasDerivAt_sigma_r (x 1) (x 2)).fun_div (K.hasDerivAt_delta_r (x 1)) hdel
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [metricCoordDeriv]

private lemma metricDeriv_r_22 (K : KerrSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => K.metric y 2 2) x = K.metricCoordDeriv 1 x 2 2 := by
  have hfun : (fun s => K.metric (Function.update x 1 s) 2 2)
      = fun s => K.sigma s (x 2) := by funext s; simp [metric]
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (K.hasDerivAt_sigma_r (x 1) (x 2)))]
  simp [metricCoordDeriv]

private lemma metricDeriv_r_33 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.metric y 3 3) x = K.metricCoordDeriv 1 x 3 3 := by
  have hfun : (fun s => K.metric (Function.update x 1 s) 3 3)
      = fun s => K.axialFactor s (x 2) * Real.sin (x 2) ^ 2 / K.sigma s (x 2) := by
    funext s; simp [metric]
  have hnum := (K.hasDerivAt_axialFactor_r (x 1) (x 2)).mul_const (Real.sin (x 2) ^ 2)
  have hq := hnum.fun_div (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hq)]
  have hval : K.metricCoordDeriv 1 x 3 3 = Real.sin (x 2) ^ 2 *
      ((4 * x 1 * (x 1 ^ 2 + K.a ^ 2) - K.a ^ 2 * (2 * x 1 - 2 * K.M) * Real.sin (x 2) ^ 2)
          * K.sigma (x 1) (x 2) - 2 * x 1 * K.axialFactor (x 1) (x 2))
        / K.sigma (x 1) (x 2) ^ 2 := by
    simp [metricCoordDeriv]
  rw [hval]
  ring

private lemma metricDeriv_r_30 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.metric y 3 0) x = K.metricCoordDeriv 1 x 3 0 := by
  have hs : (fun y => K.metric y 3 0) = fun y => K.metric y 0 3 := by
    funext y; exact (K.metric_symm y).apply 0 3
  rw [hs, metricDeriv_r_03 K x hsig]
  simp [metricCoordDeriv]

private lemma metricDeriv_r (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (i j : Fin 4) :
    coordDeriv 1 (fun y => K.metric y i j) x = K.metricCoordDeriv 1 x i j := by
  fin_cases i <;> fin_cases j
  · exact metricDeriv_r_00 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_r_03 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_r_11 K x hdel
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_r_22 K x
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_r_30 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_r_33 K x hsig

private lemma metricDeriv_theta_00 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.metric y 0 0) x = K.metricCoordDeriv 2 x 0 0 := by
  have hfun : (fun t => K.metric (Function.update x 2 t) 0 0)
      = fun t => -(1 - 2 * K.M * x 1 / K.sigma (x 1) t) := by funext t; simp [metric]
  have hq := (hasDerivAt_const (x 2) (2 * K.M * x 1)).fun_div
    (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig
  have hd := ((hasDerivAt_const (x 2) 1).fun_sub hq).fun_neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp only [metricCoordDeriv, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte]
  ring

private lemma metricDeriv_theta_03 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.metric y 0 3) x = K.metricCoordDeriv 2 x 0 3 := by
  have hfun : (fun t => K.metric (Function.update x 2 t) 0 3)
      = fun t => -(2 * K.M * K.a * x 1 * Real.sin t ^ 2 / K.sigma (x 1) t) := by
    funext t; simp [metric]
  have hsinSq : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  have hm := hsinSq.const_mul (2 * K.M * K.a * x 1)
  have hq := (hm.fun_div (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig).fun_neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hq)]
  have hval : K.metricCoordDeriv 2 x 0 3 =
      -4 * K.M * K.a * x 1 * Real.sin (x 2) * Real.cos (x 2) * (x 1 ^ 2 + K.a ^ 2)
        / K.sigma (x 1) (x 2) ^ 2 := by
    simp [metricCoordDeriv]
  rw [hval]
  field_simp [hsig]
  simp only [sigma, Real.sin_sq (x 2)]
  ring

private lemma metricDeriv_theta_11 (K : KerrSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => K.metric y 1 1) x = K.metricCoordDeriv 2 x 1 1 := by
  have hfun : (fun t => K.metric (Function.update x 2 t) 1 1)
      = fun t => K.sigma (x 1) t / K.delta (x 1) := by funext t; simp [metric]
  have hd := (K.hasDerivAt_sigma_theta (x 1) (x 2)).div_const (K.delta (x 1))
  have hval : K.metricCoordDeriv 2 x 1 1 =
      -2 * K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / K.delta (x 1) := by
    simp [metricCoordDeriv]
  rw [coordDeriv, hfun, hd.deriv, hval]

private lemma metricDeriv_theta_22 (K : KerrSpacetime) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => K.metric y 2 2) x = K.metricCoordDeriv 2 x 2 2 := by
  have hfun : (fun t => K.metric (Function.update x 2 t) 2 2)
      = fun t => K.sigma (x 1) t := by funext t; simp [metric]
  have hval : K.metricCoordDeriv 2 x 2 2 = -2 * K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2) := by
    simp [metricCoordDeriv]
  rw [coordDeriv, hfun, (K.hasDerivAt_sigma_theta (x 1) (x 2)).deriv, hval]

private lemma metricDeriv_theta_33 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.metric y 3 3) x = K.metricCoordDeriv 2 x 3 3 := by
  have hfun : (fun t => K.metric (Function.update x 2 t) 3 3)
      = fun t => K.axialFactor (x 1) t * Real.sin t ^ 2 / K.sigma (x 1) t := by
    funext t; simp [metric]
  have hsinSq : HasDerivAt (fun t : ℝ => Real.sin t ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  have hnum := (K.hasDerivAt_axialFactor_theta (x 1) (x 2)).fun_mul hsinSq
  have hq := hnum.fun_div (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hq)]
  have hval : K.metricCoordDeriv 2 x 3 3 =
      ((-2 * K.a ^ 2 * K.delta (x 1) * Real.sin (x 2) ^ 3 * Real.cos (x 2)
            + 2 * K.axialFactor (x 1) (x 2) * Real.sin (x 2) * Real.cos (x 2))
          * K.sigma (x 1) (x 2)
        + 2 * K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2) ^ 3 * K.axialFactor (x 1) (x 2))
      / K.sigma (x 1) (x 2) ^ 2 := by
    simp [metricCoordDeriv]
  rw [hval]
  ring

private lemma metricDeriv_theta_30 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.metric y 3 0) x = K.metricCoordDeriv 2 x 3 0 := by
  have hs : (fun y => K.metric y 3 0) = fun y => K.metric y 0 3 := by
    funext y; exact (K.metric_symm y).apply 0 3
  rw [hs, metricDeriv_theta_03 K x hsig]
  simp [metricCoordDeriv]

private lemma metricDeriv_theta (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (i j : Fin 4) :
    coordDeriv 2 (fun y => K.metric y i j) x = K.metricCoordDeriv 2 x i j := by
  fin_cases i <;> fin_cases j
  · exact metricDeriv_theta_00 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_theta_03 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_theta_11 K x
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_theta_22 K x
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_theta_30 K x hsig
  · simp [coordDeriv, metric, metricCoordDeriv]
  · simp [coordDeriv, metric, metricCoordDeriv]
  · exact metricDeriv_theta_33 K x hsig

/-- Complete identification of all 64 partial derivatives of `K.metric` with
`K.metricCoordDeriv`. -/
private lemma pd_metric_eq (K : KerrSpacetime) (μ : Fin 4) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (i j : Fin 4) :
    coordDeriv μ (fun y => K.metric y i j) x = K.metricCoordDeriv μ x i j := by
  fin_cases μ
  · simp [coordDeriv, metric, metricCoordDeriv, sigma, delta, axialFactor]
  · exact metricDeriv_r K x hsig hdel i j
  · exact metricDeriv_theta K x hsig i j
  · simp [coordDeriv, metric, metricCoordDeriv, sigma, delta, axialFactor]

end KerrSpacetime

end Kerr

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Boyer–Lindquist Kerr Christoffel symbols

All 20 independent Christoffel connection coefficients `KerrSpacetime.christoffel`, their
agreement with `CoordinateCurvature.christoffel`, and the contracted trace
`KerrSpacetime.christoffelTrace`.

## i. Overview

Using the coordinate partial derivatives `KerrSpacetime.metricCoordDeriv` from `Kerr.MetricDeriv`,
this module defines the analytical closed-form Christoffel symbol table `KerrSpacetime.christoffel`
(20 non-zero symmetric components) and its contracted trace `KerrSpacetime.christoffelTrace`
(`tr_r = 2 r / Σ`, `tr_θ = cot θ - 2 a² cos θ sin θ / Σ`), and establishes that
`CoordinateCurvature.christoffel K.metric K.metricInv` equals `K.christoffel` everywhere on regular
coordinates (`Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`) and on a neighborhood thereof.

## ii. Key results

- `KerrSpacetime.christoffel`, `KerrSpacetime.christoffel_symm` : explicit Christoffel symbols of
  Boyer–Lindquist Kerr spacetime and lower-index symmetry.
- `KerrSpacetime.christoffel_eq`, `KerrSpacetime.eventually_christoffel_eq` : agreement with
  `CoordinateCurvature.christoffel`.
- `KerrSpacetime.christoffelTrace`, `KerrSpacetime.sum_christoffel_trace` : contracted Christoffel
  trace `∑ ρ, Γ^ρ_{ρ μ}`.

## iii. Table of contents

- A. Explicit Boyer–Lindquist Christoffel symbols
- B. Agreement with the Levi-Civita formula and trace identity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=187). [ref: Carroll1997]
* S. Chandrasekhar, *The Mathematical Theory of Black Holes* (1983), Ch. 6. [ref: Chandrasekhar1983]
-/


namespace GeneralRelativity

namespace Kerr

open CoordinateCurvature

namespace KerrSpacetime

/-!

## A. Explicit Boyer–Lindquist Christoffel symbols

The Levi-Civita connection coefficients of a stationary axisymmetric black hole split cleanly into
non-vanishing symmetric pairs `(k, i, j)` determined by the metric polynomials `Σ` and `Δ`.

-/



/-- Lower-index symmetry of `K.christoffel`. -/
private lemma christoffel_symm (K : KerrSpacetime) (x : Fin 4 → ℝ) (k i j : Fin 4) :
    K.christoffel x k i j = K.christoffel x k j i := by
  simp only [christoffel]
  have hpair : ∀ a b : Fin 4,
      ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) ↔ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
    intro a b; tauto
  have hdiag : ∀ a : Fin 4, (j = a ∧ i = a) ↔ (i = a ∧ j = a) := fun a => and_comm
  simp only [hpair, hdiag]

/-- `K.christoffel` does not depend on the `t` (`μ = 0`) or `φ` (`μ = 3`) coordinates. -/
private lemma pd_christoffel_const_03 (K : KerrSpacetime) (x : Fin 4 → ℝ) (μ : Fin 4) (hμ : μ = 0 ∨ μ = 3)
    (k i j : Fin 4) : coordDeriv μ (fun y => K.christoffel y k i j) x = 0 := by
  rcases hμ with rfl | rfl
  · exact coordDeriv_const_slice 0 (K.christoffel x k i j)
      (fun _ => by simp [christoffel, sigma, delta])
  · exact coordDeriv_const_slice 3 (K.christoffel x k i j)
      (fun _ => by simp [christoffel, sigma, delta])

/-!

## B. Agreement with the Levi-Civita formula and trace identity

Evaluating `CoordinateCurvature.christoffel` confirms the 20 closed-form Christoffel symbols
across all 64 components and yields the logarithmic divergence formula
`∑ ρ, Γ^ρ_{ρ μ} = ∂_μ ln(Σ sin θ)`.

-/

set_option maxHeartbeats 1000000 in
/-- Upper index `k = 0` of the agreement between the coordinate Christoffel symbols and
`K.christoffel` at a regular coordinate point (`Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`). -/
private lemma christoffel_eq_raw_k0 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (i j : Fin 4) :
    CoordinateCurvature.christoffel K.metric K.metricInv x 0 i j = K.christoffel x 0 i j := by
  have hs2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [CoordinateCurvature.christoffel, Fin.sum_univ_four, K.pd_metric_eq _ x hsig hdel,
      metricInv, metricCoordDeriv, christoffel, Matrix.of_apply, Fin.ext_iff] <;> norm_num
  all_goals field_simp [hsig, hdel, hs]
  all_goals simp -failIfUnchanged only [sigma, delta, axialFactor, hs2]
  all_goals ring

set_option maxHeartbeats 1000000 in
/-- Upper index `k = 1` of the agreement between the coordinate Christoffel symbols and
`K.christoffel` at a regular coordinate point. -/
private lemma christoffel_eq_raw_k1 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (i j : Fin 4) :
    CoordinateCurvature.christoffel K.metric K.metricInv x 1 i j = K.christoffel x 1 i j := by
  have hs2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [CoordinateCurvature.christoffel, Fin.sum_univ_four, K.pd_metric_eq _ x hsig hdel,
      metricInv, metricCoordDeriv, christoffel, Matrix.of_apply, Fin.ext_iff] <;> norm_num
  all_goals field_simp [hsig, hdel, hs]
  all_goals simp -failIfUnchanged only [sigma, delta, axialFactor, hs2]
  all_goals ring

set_option maxHeartbeats 1000000 in
/-- Upper index `k = 2` of the agreement between the coordinate Christoffel symbols and
`K.christoffel` at a regular coordinate point. -/
private lemma christoffel_eq_raw_k2 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (i j : Fin 4) :
    CoordinateCurvature.christoffel K.metric K.metricInv x 2 i j = K.christoffel x 2 i j := by
  have hs2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [CoordinateCurvature.christoffel, Fin.sum_univ_four, K.pd_metric_eq _ x hsig hdel,
      metricInv, metricCoordDeriv, christoffel, Matrix.of_apply, Fin.ext_iff] <;> norm_num
  all_goals field_simp [hsig, hdel, hs]
  all_goals simp -failIfUnchanged only [sigma, delta, axialFactor, hs2]
  all_goals ring

set_option maxHeartbeats 1000000 in
/-- Upper index `k = 3` of the agreement between the coordinate Christoffel symbols and
`K.christoffel` at a regular coordinate point. -/
private lemma christoffel_eq_raw_k3 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (i j : Fin 4) :
    CoordinateCurvature.christoffel K.metric K.metricInv x 3 i j = K.christoffel x 3 i j := by
  have hs2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases i <;> fin_cases j <;>
    simp only [CoordinateCurvature.christoffel, Fin.sum_univ_four, K.pd_metric_eq _ x hsig hdel,
      metricInv, metricCoordDeriv, christoffel, Matrix.of_apply, Fin.ext_iff] <;> norm_num
  all_goals field_simp [hsig, hdel, hs]
  all_goals simp -failIfUnchanged only [sigma, delta, axialFactor, hs2]
  all_goals ring

/-- Every Christoffel symbol computed from the coordinate metric agrees with `K.christoffel` at
every regular coordinate point (`Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`). -/
private lemma christoffel_eq_raw (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (k i j : Fin 4) :
    CoordinateCurvature.christoffel K.metric K.metricInv x k i j = K.christoffel x k i j := by
  fin_cases k
  · exact K.christoffel_eq_raw_k0 x hsig hdel hs i j
  · exact K.christoffel_eq_raw_k1 x hsig hdel hs i j
  · exact K.christoffel_eq_raw_k2 x hsig hdel hs i j
  · exact K.christoffel_eq_raw_k3 x hsig hdel hs i j

/-- The regularity conditions `Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0` hold on a neighbourhood. -/
private lemma eventually_regular (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ∀ᶠ y in nhds x,
      K.sigma (y 1) (y 2) ≠ 0 ∧ K.delta (y 1) ≠ 0 ∧ Real.sin (y 2) ≠ 0 := by
  have hcSig : Continuous (fun y : Fin 4 → ℝ => K.sigma (y 1) (y 2)) := by
    simp only [sigma]; fun_prop
  have hcDel : Continuous (fun y : Fin 4 → ℝ => K.delta (y 1)) := by
    simp only [delta]; fun_prop
  have hcS : Continuous (fun y : Fin 4 → ℝ => Real.sin (y 2)) := by fun_prop
  exact (hcSig.continuousAt.eventually_ne hsig).and
    ((hcDel.continuousAt.eventually_ne hdel).and (hcS.continuousAt.eventually_ne hs))

/-- Continuity-neighborhood equality between `CoordinateCurvature.christoffel` and
`K.christoffel`. -/
private lemma eventually_christoffel_eq (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (k i j : Fin 4) :
    (fun y => CoordinateCurvature.christoffel K.metric K.metricInv y k i j)
      =ᶠ[nhds x] fun y => K.christoffel y k i j := by
  filter_upwards [K.eventually_regular x hsig hdel hs] with y ⟨hySig, hyDel, hyS⟩
  exact K.christoffel_eq_raw y hySig hyDel hyS k i j



/-- Exact contraction identity `∑ ρ, K.christoffel x ρ ρ μ = K.christoffelTrace x μ`. -/
private lemma sum_christoffel_trace (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (μ : Fin 4) :
    (∑ ρ : Fin 4, K.christoffel x ρ ρ μ) = K.christoffelTrace x μ := by
  have hs2 : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq (x 2)
  fin_cases μ
  · simp [Fin.sum_univ_four, christoffel, christoffelTrace]
  · simp only [Fin.sum_univ_four, christoffel, christoffelTrace, Fin.ext_iff]
    norm_num
    field_simp [hsig, hdel]
    simp only [sigma, delta]
    ring
  · simp only [Fin.sum_univ_four, christoffel, christoffelTrace, Fin.ext_iff]
    norm_num
    field_simp [hsig, hs]
    simp only [sigma]
    rw [hs2]
    ring
  · simp [Fin.sum_univ_four, christoffel, christoffelTrace]

/-- Every Christoffel symbol computed from the coordinate metric agrees with `K.christoffel` at
every regular coordinate point, stated with the chart-level operator. -/
private lemma christoffel_eq (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (k i j : Fin 4) :
    K.toCoordinateMetric.christoffel x k i j = K.christoffel x k i j := by
  simp only [CoordinateMetric.christoffel_apply, K.toCoordinateMetric_g,
    K.toCoordinateMetric_ginv]
  exact K.christoffel_eq_raw x hsig hdel hs k i j

end KerrSpacetime

end Kerr

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Kerr spacetime vacuum Einstein equations

Coordinate-metric proof that `KerrSpacetime` is Ricci flat, scalar flat, and satisfies the vacuum
Einstein equation `G = 0`.

## i. Overview

Using the Boyer–Lindquist Christoffel agreement `KerrSpacetime.christoffel_eq` and trace identity
`KerrSpacetime.sum_christoffel_trace` from `Kerr.Christoffel`, this module evaluates all required
partial derivatives of `KerrSpacetime.christoffel` and `KerrSpacetime.christoffelTrace` and proves
that the coordinate Ricci tensor vanishes for every index pair `(σ, ν)` at all regular points
(`Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`). It immediately follows that the scalar curvature and Einstein
tensor vanish identically.

## ii. Key results

- `KerrSpacetime.ricci`, `KerrSpacetime.einstein` : Boyer–Lindquist Kerr coordinate Ricci and
  Einstein tensors.
- `KerrSpacetime.christoffelTraceDeriv_rr`, `KerrSpacetime.christoffelTraceDeriv_rtheta`,
  `KerrSpacetime.christoffelTraceDeriv_thetar`, `KerrSpacetime.christoffelTraceDeriv_thetatheta` :
  partial derivatives of `KerrSpacetime.christoffelTrace`.
- `KerrSpacetime.ricciTensor_eq_zero` : vacuum Ricci flatness `Ric_{σ ν} = 0`.
- `KerrSpacetime.ricciScalar_eq_zero` : vanishing scalar curvature `R = 0`.
- `KerrSpacetime.einsteinTensor_eq_zero` : vacuum Einstein equations `G_{i j} = 0`.

## iii. Table of contents

- A. Trace and Christoffel partial derivatives
- B. Ricci flatness from the coordinate metric
- C. Scalar curvature and vacuum Einstein equations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 12 (Sec. 12.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=187). [ref: Carroll1997]
* S. Chandrasekhar, *The Mathematical Theory of Black Holes* (1983), Ch. 6. [ref: Chandrasekhar1983]
-/


namespace GeneralRelativity

namespace Kerr

open CoordinateCurvature

namespace KerrSpacetime

/-!

## A. Trace and Christoffel partial derivatives

Differentiating the Boyer–Lindquist Christoffel symbols and contracted trace
`tr_μ = ∂_μ ln(Σ sin θ)` along the `r` and `θ` coordinate slices prepares the cancellation of the
Ricci tensor components.

-/





private lemma hasDerivAt_sigmaPow3_r (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun s => K.sigma s θ ^ 3) (3 * K.sigma r θ ^ 2 * (2 * r)) r :=
  ((K.hasDerivAt_sigma_r r θ).pow 3).congr_deriv (by ring)

private lemma hasDerivAt_sigmaPow3_theta (K : KerrSpacetime) (r θ : ℝ) :
    HasDerivAt (fun t => K.sigma r t ^ 3)
      (3 * K.sigma r θ ^ 2 * (-2 * K.a ^ 2 * Real.cos θ * Real.sin θ)) θ :=
  ((K.hasDerivAt_sigma_theta r θ).pow 3).congr_deriv (by ring)

set_option maxHeartbeats 1000000 in
private lemma differentiableAt_christoffel_r (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (_hsig : K.sigma (x 1) (x 2) ≠ 0) (_hdel : K.delta (x 1) ≠ 0) (_hs : Real.sin (x 2) ≠ 0)
    (k i j : Fin 4) :
    DifferentiableAt ℝ (fun s => K.christoffel (Function.update x 1 s) k i j) (x 1) := by
  have _ : DifferentiableAt ℝ (fun s => K.sigma s (x 2)) (x 1) :=
    (K.hasDerivAt_sigma_r (x 1) (x 2)).differentiableAt
  have _ : DifferentiableAt ℝ K.delta (x 1) :=
    (K.hasDerivAt_delta_r (x 1)).differentiableAt
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)] <;>
    norm_num
  all_goals first
    | exact differentiableAt_const 0
    | fun_prop (disch := positivity)

set_option maxHeartbeats 1000000 in
private lemma differentiableAt_christoffel_theta (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (_hsig : K.sigma (x 1) (x 2) ≠ 0) (_hdel : K.delta (x 1) ≠ 0) (_hs : Real.sin (x 2) ≠ 0)
    (k i j : Fin 4) :
    DifferentiableAt ℝ (fun t => K.christoffel (Function.update x 2 t) k i j) (x 2) := by
  have _ : DifferentiableAt ℝ (fun t => K.sigma (x 1) t) (x 2) :=
    (K.hasDerivAt_sigma_theta (x 1) (x 2)).differentiableAt
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)] <;>
    norm_num
  all_goals first
    | exact differentiableAt_const 0
    | fun_prop (disch := positivity)

/-- Radial partial derivative of the radial trace `∂_r (K.christoffelTrace · 1)`. -/
private lemma christoffelTraceDeriv_rr (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffelTrace y 1) x
      = -2 * (x 1 ^ 2 - K.a ^ 2 * Real.cos (x 2) ^ 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun s => K.christoffelTrace (Function.update x 1 s) 1)
      = fun s => 2 * s / K.sigma s (x 2) := by funext s; simp [christoffelTrace]
  have hm : HasDerivAt (fun s : ℝ => 2 * s) 2 (x 1) :=
    ((hasDerivAt_const (x 1) 2).fun_mul (hasDerivAt_id (x 1))).congr_deriv (by ring)
  have hd := hm.fun_div (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma]
  ring

/-- Polar partial derivative of the radial trace `∂_θ (K.christoffelTrace · 1)`. -/
private lemma christoffelTraceDeriv_thetar (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffelTrace y 1) x
      = 4 * K.a ^ 2 * Real.cos (x 2) * x 1 * Real.sin (x 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun t => K.christoffelTrace (Function.update x 2 t) 1)
      = fun t => 2 * x 1 / K.sigma (x 1) t := by funext t; simp [christoffelTrace]
  have hd := (hasDerivAt_const (x 2) (2 * x 1)).fun_div
    (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  ring

/-- Radial partial derivative of the polar trace `∂_r (K.christoffelTrace · 2)`. -/
private lemma christoffelTraceDeriv_rtheta (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffelTrace y 2) x
      = 4 * K.a ^ 2 * Real.cos (x 2) * x 1 * Real.sin (x 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun s => K.christoffelTrace (Function.update x 1 s) 2)
      = fun s => Real.cos (x 2) / Real.sin (x 2)
        - 2 * K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / K.sigma s (x 2) := by
    funext s; simp [christoffelTrace]
  have hd1 := hasDerivAt_const (x 1) (Real.cos (x 2) / Real.sin (x 2))
  have hd2 := (hasDerivAt_const (x 1) (2 * K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2))).fun_div
    (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (hd1.fun_sub hd2))]
  ring

/-- Polar partial derivative of the polar trace `∂_θ (K.christoffelTrace · 2)`. -/
private lemma christoffelTraceDeriv_thetatheta (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffelTrace y 2) x
      = -(1 / Real.sin (x 2) ^ 2)
        - 2 * K.a ^ 2 * ((Real.cos (x 2) ^ 2 - Real.sin (x 2) ^ 2) * K.sigma (x 1) (x 2)
          + 2 * K.a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) ^ 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun t => K.christoffelTrace (Function.update x 2 t) 2)
      = fun t => Real.cos t / Real.sin t
        - 2 * K.a ^ 2 * (Real.cos t * Real.sin t) / K.sigma (x 1) t := by
    funext t; simp only [christoffelTrace, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]; ring
  have hcot := (Real.hasDerivAt_cos (x 2)).fun_div (Real.hasDerivAt_sin (x 2)) hs
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hnum := hcs.const_mul (2 * K.a ^ 2)
  have hq := hnum.fun_div (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (hcot.fun_sub hq))]
  have hsc := Real.sin_sq_add_cos_sq (x 2)
  field_simp [hs, hsig]
  linear_combination -K.sigma (x 1) (x 2) ^ 2 * hsc

private lemma hasDerivAt_christoffelNum_r_00 (K : KerrSpacetime) (x : Fin 4 → ℝ) :
    HasDerivAt (fun s => K.M * (s ^ 2 - K.a ^ 2 * Real.cos (x 2) ^ 2) * K.delta s)
      ((K.M * (2 * x 1)) * K.delta (x 1)
        + K.M * (x 1 ^ 2 - K.a ^ 2 * Real.cos (x 2) ^ 2) * (2 * x 1 - 2 * K.M)) (x 1) := by
  have h1 := (((hasDerivAt_pow 2 (x 1)).sub_const (K.a ^ 2 * Real.cos (x 2) ^ 2)).const_mul K.M)
  exact (h1.fun_mul (K.hasDerivAt_delta_r (x 1))).congr_deriv (by ring)

private lemma christoffelDeriv_r_00 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (_hdel : K.delta (x 1) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 0 0) x =
      (-2 * K.M * (-K.M * K.a ^ 4 * Real.cos (x 2) ^ 4
        + 8 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 2
        - 3 * K.M * x 1 ^ 4 + K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1
        - 4 * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1
        - 4 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 3 + 2 * K.a ^ 2 * x 1 ^ 3 + x 1 ^ 5))
        / K.sigma (x 1) (x 2) ^ 4 := by
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 0 0)
      = fun s => (K.M * (s ^ 2 - K.a ^ 2 * Real.cos (x 2) ^ 2) * K.delta s)
        / K.sigma s (x 2) ^ 3 := by funext s; simp [christoffel]
  have hd := (hasDerivAt_christoffelNum_r_00 K x).fun_div
    (hasDerivAt_sigmaPow3_r K (x 1) (x 2)) (pow_ne_zero 3 hsig)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma, delta]
  ring

private lemma christoffelDeriv_r_03 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 0 3) x =
      (2 * K.M * K.a * Real.sin (x 2) ^ 2 * (-K.M * K.a ^ 4 * Real.cos (x 2) ^ 4
        + 8 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 2 - 3 * K.M * x 1 ^ 4
        + K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 - 4 * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1
        - 4 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 3 + 2 * K.a ^ 2 * x 1 ^ 3 + x 1 ^ 5))
        / K.sigma (x 1) (x 2) ^ 4 := by
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 0 3)
      = fun s => -(K.a * Real.sin (x 2) ^ 2)
        * ((K.M * (s ^ 2 - K.a ^ 2 * Real.cos (x 2) ^ 2) * K.delta s) / K.sigma s (x 2) ^ 3) := by
    funext s
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    norm_num
    ring
  have hd := ((hasDerivAt_christoffelNum_r_00 K x).fun_div
    (hasDerivAt_sigmaPow3_r K (x 1) (x 2)) (pow_ne_zero 3 hsig)).const_mul
      (-(K.a * Real.sin (x 2) ^ 2))
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma, delta]
  ring

private lemma christoffelDeriv_r_11 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 1 1) x =
      (2 * K.M ^ 2 * K.a ^ 4 * Real.cos (x 2) ^ 4
        + 8 * K.M ^ 2 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 2
        - 2 * K.M ^ 2 * x 1 ^ 4 - 2 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1
        - 4 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1
        - 8 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 3
        + 4 * K.M * K.a ^ 2 * x 1 ^ 3 + 2 * K.M * x 1 ^ 5 - K.a ^ 6 * Real.cos (x 2) ^ 4
        + K.a ^ 6 * Real.cos (x 2) ^ 2 + K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 2 - K.a ^ 4 * x 1 ^ 2
        + 3 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 4 - 3 * K.a ^ 2 * x 1 ^ 4)
        / (K.sigma (x 1) (x 2) ^ 2 * K.delta (x 1) ^ 2) := by
  let c0 : ℝ := -K.M * K.a ^ 2 * Real.cos (x 2) ^ 2
  let c1 : ℝ := K.a ^ 2 * Real.cos (x 2) ^ 2 - K.a ^ 2
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 1 1)
      = fun s => (-(c0 + K.M * s ^ 2 + c1 * s)) / (K.sigma s (x 2) * K.delta s) := by
    funext s
    simp only [christoffel, c0, c1, Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    norm_num
    ring
  have hnum : HasDerivAt (fun s => -(c0 + K.M * s ^ 2 + c1 * s))
      (-(2 * K.M * x 1 + c1)) (x 1) := by
    have h1 := ((hasDerivAt_pow 2 (x 1)).const_mul K.M).const_add c0
    have h2 := (hasDerivAt_id' (x 1)).const_mul c1
    exact ((h1.fun_add h2).fun_neg).congr_deriv (by ring)
  have hden := (K.hasDerivAt_sigma_r (x 1) (x 2)).fun_mul (K.hasDerivAt_delta_r (x 1))
  have hd := hnum.fun_div hden (mul_ne_zero hsig hdel)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig, hdel]
  simp only [sigma, delta, c0, c1]
  ring

private lemma christoffelDeriv_r_12 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 1 2) x =
      2 * K.a ^ 2 * Real.cos (x 2) * x 1 * Real.sin (x 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 1 2)
      = fun s => -K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2) / K.sigma s (x 2) := by
    funext s; simp [christoffel]
  have hd := (hasDerivAt_const (x 1) (-K.a ^ 2 * Real.cos (x 2) * Real.sin (x 2))).fun_div
    (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  ring

private lemma christoffelDeriv_r_22 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 2 2) x =
      -(-4 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 + K.a ^ 4 * Real.cos (x 2) ^ 2
        + 3 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 2 - K.a ^ 2 * x 1 ^ 2 + x 1 ^ 4)
        / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 2 2)
      = fun s => (-s * K.delta s) / K.sigma s (x 2) := by funext s; simp [christoffel]
  have hnum := (hasDerivAt_id' (x 1)).fun_neg.fun_mul (K.hasDerivAt_delta_r (x 1))
  have hd := hnum.fun_div (K.hasDerivAt_sigma_r (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma, delta]
  ring

private lemma christoffelDeriv_r_33 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 1 (fun y => K.christoffel y 1 3 3) x =
      (-Real.sin (x 2) ^ 2 * (2 * K.M ^ 2 * K.a ^ 6 * Real.cos (x 2) ^ 6
        - 2 * K.M ^ 2 * K.a ^ 6 * Real.cos (x 2) ^ 4
        - 16 * K.M ^ 2 * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 2
        + 16 * K.M ^ 2 * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 2
        + 6 * K.M ^ 2 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 4 - 6 * K.M ^ 2 * K.a ^ 2 * x 1 ^ 4
        - 6 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 6 * x 1
        + 10 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 4 * x 1
        - 8 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 2 * x 1
        - 12 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 3 + 4 * K.M * K.a ^ 4 * x 1 ^ 3
        - 6 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 5 + 2 * K.M * K.a ^ 2 * x 1 ^ 5
        + K.a ^ 8 * Real.cos (x 2) ^ 6 + 3 * K.a ^ 6 * Real.cos (x 2) ^ 6 * x 1 ^ 2
        + K.a ^ 6 * Real.cos (x 2) ^ 4 * x 1 ^ 2 + 7 * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 4
        - K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 4 + 5 * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 6
        - K.a ^ 2 * x 1 ^ 6 + x 1 ^ 8)) / K.sigma (x 1) (x 2) ^ 4 := by
  let k0 : ℝ := -K.M * K.a ^ 4 * Real.cos (x 2) ^ 4 + K.M * K.a ^ 4 * Real.cos (x 2) ^ 2
  let k2 : ℝ := K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 - K.M * K.a ^ 2
  let k1 : ℝ := K.a ^ 4 * Real.cos (x 2) ^ 4
  let k3 : ℝ := 2 * K.a ^ 2 * Real.cos (x 2) ^ 2
  let P : ℝ → ℝ := fun s => k0 + k1 * s + k2 * s ^ 2 + k3 * s ^ 3 + s ^ 5
  let P' : ℝ := k1 + 2 * k2 * x 1 + 3 * k3 * x 1 ^ 2 + 5 * x 1 ^ 4
  have hP : HasDerivAt P P' (x 1) := by
    have h1 := ((hasDerivAt_id' (x 1)).const_mul k1).const_add k0
    have h2 := ((hasDerivAt_pow 2 (x 1)).const_mul k2)
    have h3 := ((hasDerivAt_pow 3 (x 1)).const_mul k3)
    have h5 := hasDerivAt_pow 5 (x 1)
    exact (((h1.fun_add h2).fun_add h3).fun_add h5).congr_deriv (by simp only [P']; ring)
  have hfun : (fun s => K.christoffel (Function.update x 1 s) 1 3 3)
      = fun s => -(Real.sin (x 2) ^ 2) * (K.delta s * P s / K.sigma s (x 2) ^ 3) := by
    funext s
    simp only [christoffel, P, k0, k1, k2, k3, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    norm_num
    ring
  have hd := (((K.hasDerivAt_delta_r (x 1)).fun_mul hP).fun_div
    (hasDerivAt_sigmaPow3_r K (x 1) (x 2)) (pow_ne_zero 3 hsig)).const_mul
      (-(Real.sin (x 2) ^ 2))
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma, delta, P, P', k0, k1, k2, k3]
  ring

private lemma christoffelDeriv_theta_00 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 0 0) x =
      2 * K.M * K.a ^ 2 * x 1 * (-K.a ^ 2 * Real.cos (x 2) ^ 4
        - 5 * K.a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) ^ 2
        - Real.cos (x 2) ^ 2 * x 1 ^ 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2)
        / K.sigma (x 1) (x 2) ^ 4 := by
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 0 0)
      = fun t => (-2 * K.M * K.a ^ 2 * x 1)
        * (Real.cos t * Real.sin t / K.sigma (x 1) t ^ 3) := by
    funext t
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
    ring
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hd := (hcs.fun_div (hasDerivAt_sigmaPow3_theta K (x 1) (x 2))
    (pow_ne_zero 3 hsig)).const_mul (-2 * K.M * K.a ^ 2 * x 1)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma]
  ring

private lemma christoffelDeriv_theta_03 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 0 3) x =
      -2 * K.M * K.a * x 1 * (K.a ^ 2 + x 1 ^ 2) * (-K.a ^ 2 * Real.cos (x 2) ^ 4
        - 5 * K.a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) ^ 2
        - Real.cos (x 2) ^ 2 * x 1 ^ 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2)
        / K.sigma (x 1) (x 2) ^ 4 := by
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 0 3)
      = fun t => (2 * K.M * K.a * x 1 * (K.a ^ 2 + x 1 ^ 2))
        * (Real.cos t * Real.sin t / K.sigma (x 1) t ^ 3) := by
    funext t
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
    ring
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hd := (hcs.fun_div (hasDerivAt_sigmaPow3_theta K (x 1) (x 2))
    (pow_ne_zero 3 hsig)).const_mul (2 * K.M * K.a * x 1 * (K.a ^ 2 + x 1 ^ 2))
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma]
  ring

private lemma christoffelDeriv_theta_11 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 1 1) x =
      -K.a ^ 2 * (-K.a ^ 2 * Real.cos (x 2) ^ 4
        - K.a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) ^ 2
        - Real.cos (x 2) ^ 2 * x 1 ^ 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2)
        / (K.sigma (x 1) (x 2) ^ 2 * K.delta (x 1)) := by
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 1 1)
      = fun t => (K.a ^ 2 / K.delta (x 1)) * (Real.cos t * Real.sin t / K.sigma (x 1) t) := by
    funext t
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
    ring
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hd := (hcs.fun_div (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig).const_mul
    (K.a ^ 2 / K.delta (x 1))
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig, hdel]
  simp only [sigma]
  ring

private lemma christoffelDeriv_theta_12 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 1 2) x =
      2 * K.a ^ 2 * Real.cos (x 2) * x 1 * Real.sin (x 2) / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 1 2)
      = fun t => x 1 / K.sigma (x 1) t := by funext t; simp [christoffel]
  have hd := (hasDerivAt_const (x 2) (x 1)).fun_div
    (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  ring

private lemma christoffelDeriv_theta_22 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 2 2) x =
      K.a ^ 2 * (-K.a ^ 2 * Real.cos (x 2) ^ 4
        - K.a ^ 2 * Real.cos (x 2) ^ 2 * Real.sin (x 2) ^ 2
        - Real.cos (x 2) ^ 2 * x 1 ^ 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2)
        / K.sigma (x 1) (x 2) ^ 2 := by
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 2 2)
      = fun t => (-K.a ^ 2) * (Real.cos t * Real.sin t / K.sigma (x 1) t) := by
    funext t
    simp only [christoffel, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
    ring
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hd := (hcs.fun_div (K.hasDerivAt_sigma_theta (x 1) (x 2)) hsig).const_mul (-K.a ^ 2)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma]
  ring

private lemma christoffelDeriv_theta_33 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) :
    coordDeriv 2 (fun y => K.christoffel y 2 3 3) x =
      (2 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 8 * x 1
        + 2 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 6 * x 1 * Real.sin (x 2) ^ 2
        - 2 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 4 * x 1
        - 10 * K.M * K.a ^ 6 * Real.cos (x 2) ^ 2 * x 1 * Real.sin (x 2) ^ 2
        + 6 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 6 * x 1 ^ 3
        + 2 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 3 * Real.sin (x 2) ^ 2
        - 4 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 3
        - 20 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 3 * Real.sin (x 2) ^ 2
        - 2 * K.M * K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 3
        + 2 * K.M * K.a ^ 4 * x 1 ^ 3 * Real.sin (x 2) ^ 2
        + 4 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 4 * x 1 ^ 5
        - 12 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 5 * Real.sin (x 2) ^ 2
        - 4 * K.M * K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 5
        + 4 * K.M * K.a ^ 2 * x 1 ^ 5 * Real.sin (x 2) ^ 2
        - K.a ^ 8 * Real.cos (x 2) ^ 8 - K.a ^ 8 * Real.cos (x 2) ^ 6 * Real.sin (x 2) ^ 2
        - K.a ^ 6 * Real.cos (x 2) ^ 8 * x 1 ^ 2
        - K.a ^ 6 * Real.cos (x 2) ^ 6 * x 1 ^ 2 * Real.sin (x 2) ^ 2
        - 3 * K.a ^ 6 * Real.cos (x 2) ^ 6 * x 1 ^ 2
        - K.a ^ 6 * Real.cos (x 2) ^ 4 * x 1 ^ 2 * Real.sin (x 2) ^ 2
        - 3 * K.a ^ 4 * Real.cos (x 2) ^ 6 * x 1 ^ 4
        - K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 4 * Real.sin (x 2) ^ 2
        - 3 * K.a ^ 4 * Real.cos (x 2) ^ 4 * x 1 ^ 4
        + K.a ^ 4 * Real.cos (x 2) ^ 2 * x 1 ^ 4 * Real.sin (x 2) ^ 2
        - 3 * K.a ^ 2 * Real.cos (x 2) ^ 4 * x 1 ^ 6
        + K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 6 * Real.sin (x 2) ^ 2
        - K.a ^ 2 * Real.cos (x 2) ^ 2 * x 1 ^ 6
        + K.a ^ 2 * x 1 ^ 6 * Real.sin (x 2) ^ 2
        - Real.cos (x 2) ^ 2 * x 1 ^ 8 + x 1 ^ 8 * Real.sin (x 2) ^ 2)
        / K.sigma (x 1) (x 2) ^ 4 := by
  let c4 : ℝ := -2 * K.M * K.a ^ 4 * x 1 + K.a ^ 6 + K.a ^ 4 * x 1 ^ 2
  let c2 : ℝ := -4 * K.M * K.a ^ 2 * x 1 ^ 3 + 2 * K.a ^ 4 * x 1 ^ 2 + 2 * K.a ^ 2 * x 1 ^ 4
  let c0 : ℝ := 2 * K.M * K.a ^ 4 * x 1 + 4 * K.M * K.a ^ 2 * x 1 ^ 3
    + K.a ^ 2 * x 1 ^ 4 + x 1 ^ 6
  let Q : ℝ → ℝ := fun t => c4 * Real.cos t ^ 4 + c2 * Real.cos t ^ 2 + c0
  let Q' : ℝ := -4 * c4 * Real.cos (x 2) ^ 3 * Real.sin (x 2)
    - 2 * c2 * Real.cos (x 2) * Real.sin (x 2)
  have hQ : HasDerivAt Q Q' (x 2) := by
    have h4 := (((hasDerivAt_pow 4 (Real.cos (x 2))).comp (x 2)
      (Real.hasDerivAt_cos (x 2))).const_mul c4)
    have h2 := (((hasDerivAt_pow 2 (Real.cos (x 2))).comp (x 2)
      (Real.hasDerivAt_cos (x 2))).const_mul c2)
    exact ((h4.fun_add h2).fun_add (hasDerivAt_const (x 2) c0)).congr_deriv
      (by simp only [Q']; ring)
  have hfun : (fun t => K.christoffel (Function.update x 2 t) 2 3 3)
      = fun t => -((Real.cos t * Real.sin t) * Q t / K.sigma (x 1) t ^ 3) := by
    funext t
    simp only [christoffel, Q, c4, c2, c0, Fin.ext_iff, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    norm_num
    ring
  have hcs := (Real.hasDerivAt_cos (x 2)).fun_mul (Real.hasDerivAt_sin (x 2))
  have hd := (((hcs.fun_mul hQ).fun_div
    (hasDerivAt_sigmaPow3_theta K (x 1) (x 2)) (pow_ne_zero 3 hsig)).fun_neg)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  field_simp [hsig]
  simp only [sigma, Q, c4, c2, c0]
  ring

/-!

## B. Ricci flatness from the coordinate metric

Contracting all Riemann contributions using the trace derivative identities shows that every
component `Ric_{σ ν}` vanishes across both the `(t, φ)` and `(r, θ)` blocks and the off-block
entries.

-/

private lemma sum_pd_christoffel_diag (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (σ ν : Fin 4) :
    (∑ ρ : Fin 4, coordDeriv ν (fun y => K.christoffel y ρ ρ σ) x)
      = if ν = 1 ∨ ν = 2 then coordDeriv ν (fun y => K.christoffelTrace y σ) x else 0 := by
  have hcongrTr : (fun y => ∑ ρ : Fin 4, K.christoffel y ρ ρ σ) =ᶠ[nhds x]
      fun y => K.christoffelTrace y σ := by
    have hcSig : Continuous (fun y : Fin 4 → ℝ => K.sigma (y 1) (y 2)) := by
      simp only [sigma]; fun_prop
    have hcDel : Continuous (fun y : Fin 4 → ℝ => K.delta (y 1)) := by
      simp only [delta]; fun_prop
    have hcS : Continuous (fun y : Fin 4 → ℝ => Real.sin (y 2)) := by fun_prop
    filter_upwards [(hcSig.continuousAt.eventually_ne hsig).and
      ((hcDel.continuousAt.eventually_ne hdel).and (hcS.continuousAt.eventually_ne hs))]
      with y ⟨h1, h2, h3⟩
    exact K.sum_christoffel_trace y h1 h2 h3 σ
  have hν : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  rcases hν with rfl | rfl | rfl | rfl
  · simp [K.pd_christoffel_const_03 x 0 (Or.inl rfl)]
  · simp only [Fin.isValue, true_or, ↓reduceIte]
    rw [← coordDeriv_sum 1 (fun ρ y => K.christoffel y ρ ρ σ) x
      (fun ρ => differentiableAt_christoffel_r K x hsig hdel hs ρ ρ σ)]
    exact coordDeriv_congr_nhds 1 x hcongrTr
  · simp only [Fin.isValue, or_true, ↓reduceIte]
    rw [← coordDeriv_sum 2 (fun ρ y => K.christoffel y ρ ρ σ) x
      (fun ρ => differentiableAt_christoffel_theta K x hsig hdel hs ρ ρ σ)]
    exact coordDeriv_congr_nhds 2 x hcongrTr
  · simp [K.pd_christoffel_const_03 x 3 (Or.inr rfl)]

private lemma ricciOf_eq_sum (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (σ ν : Fin 4) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x σ ν
      = coordDeriv 1 (fun y => K.christoffel y 1 ν σ) x
        + coordDeriv 2 (fun y => K.christoffel y 2 ν σ) x
        - (if ν = 1 ∨ ν = 2 then coordDeriv ν (fun y => K.christoffelTrace y σ) x else 0)
        + ∑ lam : Fin 4, K.christoffelTrace x lam * K.christoffel x lam ν σ
        - ∑ ρ : Fin 4, ∑ lam : Fin 4,
          K.christoffel x ρ ν lam * K.christoffel x lam ρ σ := by
  have hev : ∀ k i j,
      (fun y => CoordinateCurvature.christoffel K.metric K.metricInv y k i j)
        =ᶠ[nhds x] fun y => K.christoffel y k i j :=
    K.eventually_christoffel_eq x hsig hdel hs
  have hpt : ∀ k i j,
      CoordinateCurvature.christoffel K.metric K.metricInv x k i j = K.christoffel x k i j :=
    K.christoffel_eq x hsig hdel hs
  have hpd : ∀ μ k i j,
      coordDeriv μ (fun y => CoordinateCurvature.christoffel K.metric K.metricInv y k i j) x
        = coordDeriv μ (fun y => K.christoffel y k i j) x :=
    fun μ k i j => coordDeriv_congr_nhds μ x (hev k i j)
  have hsumG : ∀ lam, (∑ ρ : Fin 4, K.christoffel x ρ ρ lam) = K.christoffelTrace x lam :=
    K.sum_christoffel_trace x hsig hdel hs
  have htr_pd := sum_pd_christoffel_diag K x hsig hdel hs σ ν
  simp only [CoordinateCurvature.ricciTensor, CoordinateCurvature.riemann, hpd, hpt,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ ρ : Fin 4, coordDeriv ρ (fun y => K.christoffel y ρ ν σ) x)
      = coordDeriv 1 (fun y => K.christoffel y 1 ν σ) x
        + coordDeriv 2 (fun y => K.christoffel y 2 ν σ) x := by
    simp [Fin.sum_univ_four, K.pd_christoffel_const_03 x 0 (Or.inl rfl),
      K.pd_christoffel_const_03 x 3 (Or.inr rfl)]
  have h3 : (∑ ρ : Fin 4, ∑ lam : Fin 4,
    K.christoffel x ρ ρ lam * K.christoffel x lam ν σ)
      = ∑ lam : Fin 4, K.christoffelTrace x lam * K.christoffel x lam ν σ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [← Finset.sum_mul, hsumG lam]
  rw [h1, htr_pd, h3]
  ring

private lemma christoffel_swap_slice (K : KerrSpacetime) (k i j : Fin 4) :
    (fun y => K.christoffel y k i j) = fun y => K.christoffel y k j i :=
  funext fun y => K.christoffel_symm y k i j

private lemma sin_pow_four_eq (θ : ℝ) :
    Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
  rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, Real.sin_sq]

private lemma ricciOf_00 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 0 0 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 0 0, christoffelDeriv_r_00 K x hsig hdel,
    christoffelDeriv_theta_00 K x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_03 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 0 3 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 0 3,
    christoffel_swap_slice K 1 3 0, christoffel_swap_slice K 2 3 0,
    christoffelDeriv_r_03 K x hsig, christoffelDeriv_theta_03 K x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_30 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 3 0 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 3 0, christoffelDeriv_r_03 K x hsig,
    christoffelDeriv_theta_03 K x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_11 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 1 1 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 1 1, christoffelDeriv_r_11 K x hsig hdel,
    christoffelDeriv_theta_11 K x hsig hdel]
  simp only [Fin.isValue, ↓reduceIte, true_or]
  rw [K.christoffelTraceDeriv_rr x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_12 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 1 2 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 1 2,
    christoffel_swap_slice K 1 2 1, christoffel_swap_slice K 2 2 1,
    christoffelDeriv_r_12 K x hsig, christoffelDeriv_theta_12 K x hsig]
  simp only [Fin.isValue, ↓reduceIte, or_true]
  rw [K.christoffelTraceDeriv_thetar x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_21 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 2 1 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 2 1, christoffelDeriv_r_12 K x hsig,
    christoffelDeriv_theta_12 K x hsig]
  simp only [Fin.isValue, ↓reduceIte, true_or]
  rw [K.christoffelTraceDeriv_rtheta x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_22 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 2 2 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 2 2, christoffelDeriv_r_22 K x hsig,
    christoffelDeriv_theta_22 K x hsig]
  simp only [Fin.isValue, ↓reduceIte, or_true]
  rw [K.christoffelTraceDeriv_thetatheta x hsig hs]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma ricciOf_33 (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x 3 3 = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs 3 3, christoffelDeriv_r_33 K x hsig,
    christoffelDeriv_theta_33 K x hsig]
  simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff] <;> norm_num <;>
    field_simp <;>
    simp -failIfUnchanged only [sigma, delta, Real.sin_sq, sin_pow_four_eq] <;> ring

private lemma christoffelDeriv_zero_of_const (K : KerrSpacetime) (x : Fin 4 → ℝ) (μ k i j : Fin 4)
    (h : ∀ s, K.christoffel (Function.update x μ s) k i j = 0) :
    coordDeriv μ (fun y => K.christoffel y k i j) x = 0 :=
  coordDeriv_const_slice μ 0 h

private lemma christoffelTraceDeriv_zero_of_const (K : KerrSpacetime) (x : Fin 4 → ℝ) (μ σ : Fin 4)
    (h : ∀ s, K.christoffelTrace (Function.update x μ s) σ = 0) :
    coordDeriv μ (fun y => K.christoffelTrace y σ) x = 0 :=
  coordDeriv_const_slice μ 0 h

private lemma ricciOf_offblock (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (σ ν : Fin 4)
    (hoff : (σ = 0 ∧ (ν = 1 ∨ ν = 2)) ∨ ((σ = 1 ∨ σ = 2) ∧ (ν = 0 ∨ ν = 3))
      ∨ (σ = 3 ∧ (ν = 1 ∨ ν = 2))) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x σ ν = 0 := by
  rw [ricciOf_eq_sum K x hsig hdel hs σ ν]
  rcases hoff with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  all_goals
    rw [christoffelDeriv_zero_of_const K x 1 1 _ _ (fun _ => by simp [christoffel]),
      christoffelDeriv_zero_of_const K x 2 2 _ _ (fun _ => by simp [christoffel])]
    simp only [Fin.isValue, Fin.reduceEq, or_self, true_or, or_true, ↓reduceIte]
    try rw [christoffelTraceDeriv_zero_of_const K x _ _ (fun _ => by simp [christoffelTrace])]
    simp only [Fin.sum_univ_four, christoffelTrace, christoffel, Fin.ext_iff]
    norm_num

/-- The Boyer–Lindquist Kerr metric has identically vanishing Ricci tensor at every regular
coordinate point (`Σ ≠ 0`, `Δ ≠ 0`, `sin θ ≠ 0`) through `GeneralRelativity.CoordinateCurvature`. -/
private lemma ricciTensor_eq_zero_raw (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (σ ν : Fin 4) :
    CoordinateCurvature.ricciTensor K.metric K.metricInv x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν
  · exact ricciOf_00 K x hsig hdel hs
  · exact ricciOf_offblock K x hsig hdel hs 0 1 (by simp)
  · exact ricciOf_offblock K x hsig hdel hs 0 2 (by simp)
  · exact ricciOf_03 K x hsig hdel hs
  · exact ricciOf_offblock K x hsig hdel hs 1 0 (by simp)
  · exact ricciOf_11 K x hsig hdel hs
  · exact ricciOf_12 K x hsig hdel hs
  · exact ricciOf_offblock K x hsig hdel hs 1 3 (by simp)
  · exact ricciOf_offblock K x hsig hdel hs 2 0 (by simp)
  · exact ricciOf_21 K x hsig hdel hs
  · exact ricciOf_22 K x hsig hdel hs
  · exact ricciOf_offblock K x hsig hdel hs 2 3 (by simp)
  · exact ricciOf_30 K x hsig hdel hs
  · exact ricciOf_offblock K x hsig hdel hs 3 1 (by simp)
  · exact ricciOf_offblock K x hsig hdel hs 3 2 (by simp)
  · exact ricciOf_33 K x hsig hdel hs

/-!

## C. Scalar curvature and vacuum Einstein equations

Contraction of the vanishing Ricci tensor yields zero scalar curvature and vacuum Einstein
equations `G = 0`.

-/











end KerrSpacetime

end Kerr

end GeneralRelativity

end

open GeneralRelativity GeneralRelativity.CoordinateCurvature GeneralRelativity.Kerr GeneralRelativity.Kerr.KerrSpacetime

theorem solution (K : KerrSpacetime) (x : Fin 4 → ℝ)
    (hsig : K.sigma (x 1) (x 2) ≠ 0) (hdel : K.delta (x 1) ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (σ ν : Fin 4) :
    K.toCoordinateMetric.ricciTensor x σ ν = 0 := by
  simp only [CoordinateMetric.ricciTensor_apply, K.toCoordinateMetric_g,
    K.toCoordinateMetric_ginv]
  exact K.ricciTensor_eq_zero_raw x hsig hdel hs σ ν
