-- Prove2me | Theorems.hex_39.hex_aa.Thm_SingularityLab_Scalar_scalar_raychaudhuri_iff
-- name    : SingularityLab.Scalar.scalar_raychaudhuri_iff
-- status  : Proved
-- author  : @He Wang
-- created : 2026-12-10T18:44:29.878162+00:00
-- url     : https://prove2.me/theorems/39aa5952-a278-5aa5-aca7-5438850eeda0
-- title:
--   Scalar Raychaudhuri equation and amplitude equation are equivalent
-- statement:
--   Let $d\ne0$, let $W,W',W'':\mathbb R\to\mathbb R$, and fix $t\in\mathbb R$. Assume that $W$ has derivative $W'(t)$ at $t$, that $W'$ has derivative $W''(t)$ at $t$, and that $W(t)\ne0$. Define $\theta(s)=dW'(s)/W(s)$ and let $\sigma^2,R\in\mathbb R$ be arbitrary real numbers. Then
--   $$\theta'(t)=-\frac{\theta(t)^2}{d}-\sigma^2-R\quad\Longleftrightarrow\quad W''(t)=-\frac{R+\sigma^2}{d}W(t).$$
--   Here $\sigma^2$ is a variable name, not an implicit nonnegativity hypothesis. The result is an equivalence of scalar equations; it does not derive Raychaudhuri's equation from a spacetime connection or curvature tensor.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/ThetaBridge.lean, SingularityLab.Scalar.scalar_raychaudhuri_iff, lines 54–71. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/ThetaBridge.lean#L54-L71. The exact Lean statement and proof are supplied to Prove2Me.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Scalar/ThetaBridge.lean#L54-L71 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SingularityLab_Scalar_ThetaExpansion


/-!
# SG-01 §2.3: scalar θ/W bridge

On the region `W > 0` put `θ = d W' / W` (`d > 0`; in the geometric reading `d = n - 1` for a
timelike and `d = n - 2` for a null congruence in `n` spacetime dimensions).  From genuine
second-order differentiability we prove the Riccati identity

`θ' + θ² / d = d W'' / W`.

With the frozen focusing convention `θ' = -θ²/d - ‖σ‖² - ℛ` (`ℛ` a Ricci focusing coefficient,
`‖σ‖² ≥ 0` the shear square) this is equivalent to `W'' = -((ℛ + ‖σ‖²)/d) W`.

**Status of the geometric bridge.**  Everything in this file is an identity / implication between
*scalar* equations.  The Raychaudhuri equation enters only as an explicit hypothesis on real
functions `σsq`, `R`; it is *not* derived here from a connection, a geodesic congruence or a
curvature tensor (no such objects exist in this project yet, see `notes/SG_00_ENV.md`).
Status: "scalar identity proved; geometric bridge pending" (SG-02).

The blow-up `θ → -∞` at the first zero of `W` proved here is a statement about scalar functions.
Only after a bridge identifying `W` with the geometric Jacobi/volume amplitude of a congruence, with
the appropriate boundary conditions, may it be read as a caustic or focal point.  Even then it is
**not** geodesic incompleteness: an individual geodesic can be continued through a caustic.
-/

namespace SingularityLab.Scalar

open Set Filter Topology intervalIntegral



section Bridge

variable {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ}











end Bridge

section Focusing

variable {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ}





end Focusing

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
open SingularityLab.Scalar
variable {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ}

theorem SingularityLab.Scalar.scalar_raychaudhuri_iff (hd : d ≠ 0)
    (hW : HasDerivAt W (W' t) t) (hW' : HasDerivAt W' (W'' t) t) (hWt : W t ≠ 0)
    (σsq R : ℝ) :
    deriv (expansion d W W') t = -(expansion d W W' t ^ 2 / d) - σsq - R ↔
      W'' t = -((R + σsq) / d) * W t := by sorry
