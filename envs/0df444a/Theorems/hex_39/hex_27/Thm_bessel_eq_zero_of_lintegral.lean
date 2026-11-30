-- Prove2me | Theorems.hex_39.hex_27.Thm_bessel_eq_zero_of_lintegral
-- name    : bessel_eq_zero_of_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:35.542119+00:00
-- url     : https://prove2.me/theorems/3927dae0-1213-4508-ae12-8ba0687a156f
-- title:
--   bessel eq zero of lintegral: bessel eq zero of lintegral
-- statement:
--   A solution of Bessel's equation on `(a, ∞)` with `∫ ρ (|f'|² + |f|²) dρ < ∞` vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3312-L3402
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3312-L3402

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem bessel_eq_zero_of_lintegral {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) {n : ℤ} {f f' : ℝ → ℂ}
    (hf : ∀ ρ, a < ρ → HasDerivAt f (f' ρ) ρ)
    (hf' : ∀ ρ, a < ρ →
      HasDerivAt f' (-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) ρ)
    (hfin : ∫⁻ ρ in Ioi a, ENNReal.ofReal (ρ * (‖f' ρ‖ ^ 2 + ‖f ρ‖ ^ 2)) ≠ ∞) :
    ∀ ρ, a < ρ → f ρ = 0 := by sorry
