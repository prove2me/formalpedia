-- Prove2me | Theorems.hex_29.hex_c2.Thm_value_tail
-- name    : value_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:39.634609+00:00
-- url     : https://prove2.me/theorems/29c299f8-836b-5128-9100-d28ad003efe5
-- title:
--   value tail: value tail
-- statement:
--   Uniform Fourier tail bound for the values of `ψ` on circles.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2491-L2516
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2491-L2516

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem value_tail (hψ : IsHelmholtzOn k ψ (ball 0 R)) {R2 M : ℝ} (hR2 : R2 < R)
    (hM : ∀ z ∈ closedBall (0 : ℂ) R2, ‖fderiv ℝ ψ z‖ ≤ M) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 R2)
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m => ‖angCoeff ψ m ρ‖) ∧
      ∑' m : ℤ, (if N < m.natAbs then ‖angCoeff ψ m ρ‖ else 0) ≤
        t * (R2 * M) ^ 2 / 2 +
          (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by sorry
