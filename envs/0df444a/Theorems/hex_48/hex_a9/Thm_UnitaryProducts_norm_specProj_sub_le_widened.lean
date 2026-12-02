-- Prove2me | Theorems.hex_48.hex_a9.Thm_UnitaryProducts_norm_specProj_sub_le_widened
-- name    : UnitaryProducts.norm_specProj_sub_le_widened
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:47.851881+00:00
-- url     : https://prove2.me/theorems/48a9f3d0-8389-561e-8386-151f0d517528
-- title:
--   Unitary Products: norm spec Proj sub le widened
-- statement:
--   **Davis–Kahan, widened window.**  With the gap assumed for `A` only, widening the window of
--   `A'` by `δ/2` gives `‖P_{[m-c, m+c]}(A) - P_{[m-c-δ/2, m+c+δ/2]}(A')‖ ≤ 2 ‖A - A'‖ / δ`: the
--   residual form, whose two compressions of `A - A'` are at most `‖A - A'‖` because projectors are
--   contractions. The proof of the unnumbered endpoint projector estimate uses it to get $\|P_t - \tilde
--   P_t\| < 1$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L528-L538
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SinTheta.lean#L528-L538

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical

theorem UnitaryProducts.norm_specProj_sub_le_widened {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hgap : HasGap hA m c δ) :
    ‖specProj hA (Metric.closedBall m c) - specProj hA' (Metric.closedBall m (c + δ / 2))‖
      ≤ 2 * ‖A - A'‖ / δ := by sorry
