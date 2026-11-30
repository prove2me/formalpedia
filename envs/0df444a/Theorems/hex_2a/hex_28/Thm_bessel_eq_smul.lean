-- Prove2me | Theorems.hex_2a.hex_28.Thm_bessel_eq_smul
-- name    : bessel_eq_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:04.033668+00:00
-- url     : https://prove2.me/theorems/2a2837e5-7178-5a9e-870a-68e0f2f46d9b
-- title:
--   bessel eq smul: bessel eq smul
-- statement:
--   **Uniqueness for Bessel's equation.** A solution `f` bounded together with its derivative near
--   `0` is the multiple `(f ρ₀ / g ρ₀) g` of any other such solution `g` with `g ρ₀ ≠ 0`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1535-L1550
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1535-L1550

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology

theorem bessel_eq_smul {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') {M : ℝ}
    (hfM : ∀ ρ ∈ Ioo 0 R, ‖f ρ‖ ≤ M ∧ ‖f' ρ‖ ≤ M) (hgM : ∀ ρ ∈ Ioo 0 R, ‖g ρ‖ ≤ M ∧ ‖g' ρ‖ ≤ M)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo 0 R) (hg0 : g ρ₀ ≠ 0) :
    ∀ ρ ∈ Ioo 0 R, f ρ = f ρ₀ / g ρ₀ * g ρ := by sorry
