-- Prove2me | Theorems.hex_0a.hex_75.Thm_herglotz_key_ineq
-- name    : herglotz_key_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:42:22.969596+00:00
-- url     : https://prove2.me/theorems/0a756c93-946b-4701-80f1-249cbe3cb8e2
-- title:
--   herglotz key ineq: herglotz key ineq
-- statement:
--   If a Herglotz wave `u = u_a` satisfies the
--   pole inequality with constant `(D + 2) K`, `K = k²/4 · M² · 2π` (`M` a bound for `|γ_r'|`), then
--   its value `v` at `γ_r(0)` satisfies `D ‖v - V v‖² < 2 Im ⟪v, V v⟫` for the holonomy
--   `V = V_{r,k}`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2727-L2788
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2727-L2788

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotz_key_ineq (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    {k r M D : ℝ} (hcirc : ∀ θ : ℝ, (r : ℂ) * exp (θ * I) ∈ U)
    (hdAng : ∀ θ : ℝ, ‖dAng F r θ‖ ≤ M) (hD : 0 < D) (A : CircFun)
    (hpole : (D + 2) * (k ^ 2 / 4 * M ^ 2 * (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k A (F (r * exp (θ * I)))‖ ^ 2 <
          -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k A (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k A) (F (r * exp (θ * I))) (dAng F r θ))).re) :
    D * ‖herglotzVec k A (F (r * exp ((0 : ℝ) * I))) -
        holV F k r (herglotzVec k A (F (r * exp ((0 : ℝ) * I))))‖ ^ 2 <
      2 * (⟪herglotzVec k A (F (r * exp ((0 : ℝ) * I))),
        holV F k r (herglotzVec k A (F (r * exp ((0 : ℝ) * I))))⟫_ℂ).im := by sorry
