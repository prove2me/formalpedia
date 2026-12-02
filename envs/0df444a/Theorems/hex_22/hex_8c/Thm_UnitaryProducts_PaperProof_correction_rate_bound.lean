-- Prove2me | Theorems.hex_22.hex_8c.Thm_UnitaryProducts_PaperProof_correction_rate_bound
-- name    : UnitaryProducts.PaperProof.correction_rate_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:02:47.709665+00:00
-- url     : https://prove2.me/theorems/228c964d-dcea-5a31-820b-bd14d86f522e
-- title:
--   Paper Proof: correction rate bound
-- statement:
--   Section 4.1: sufficient rates for a correction. A residual bounded by
--   `cR / T²`, each of the `T` jumps bounded by `cJ / T²`, and endpoint bounds
--   `c₀ / T` and `c₁ / T` give error at most `(cR + c₀ + c₁ + cJ) / T`.
--   The constants may be fixed uniformly in `T`, giving the stated reciprocal-time order.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L134-L187
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ThmComparison.lean#L134-L187

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.correction_rate_bound {T : ℕ} (hT : 0 < T)
    (p : ℕ → ℝ) (hp : Monotone p) (ha : p 0 = 0) (hb : p (T + 1) = T)
    (K G U V R : ℝ → 𝕄) (Y : ℕ → ℝ → 𝕄) (S : Set ℝ) (hS : S.Countable)
    (hU : IsEvolution K U 0 T) (hV : IsEvolution G V 0 T)
    (hRi : IntervalIntegrable R volume 0 T)
    (hYc : ∀ j ≤ T, ContinuousOn (Y j) (Icc (p j) (p (j + 1))))
    (hYd : ∀ j ≤ T, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S →
      HasDerivAt (Y j) (K t - G t - I • (K t * Y j t - Y j t * G t) - R t) t)
    (cR c₀ c₁ cJ : ℝ)
    (hres : ∀ t ∈ Icc (0 : ℝ) T, ‖R t‖ ≤ cR / (T : ℝ) ^ 2)
    (hleft : ‖Y 0 0‖ ≤ c₀ / T) (hright : ‖Y T T‖ ≤ c₁ / T)
    (hjump : ∀ j < T, ‖Y (j + 1) (p (j + 1)) - Y j (p (j + 1))‖ ≤
      cJ / (T : ℝ) ^ 2) :
    ‖V T - U T‖ ≤ (cR + c₀ + c₁ + cJ) / T := by sorry
