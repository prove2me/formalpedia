-- Prove2me | Theorems.hex_2c.hex_9e.Thm_UnitaryProducts_PaperProof_frameIntegral_deriv_ae
-- name    : UnitaryProducts.PaperProof.frameIntegral_deriv_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:16.790992+00:00
-- url     : https://prove2.me/theorems/2c9e4a48-8edb-594b-9194-1332b052e504
-- title:
--   Paper Proof: frame Integral deriv ae
-- statement:
--   The actual derivative of the frame integral agrees almost everywhere with
--   its regulated representative, including in interval integrals.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L224-L234
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L224-L234

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frameIntegral_deriv_ae {a b : ℝ} (hab : a ≤ b) {K G V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b →
      deriv (frameIntegral K G V a) t = frameIntegrand K G V t := by sorry
