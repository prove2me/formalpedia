-- Prove2me | Theorems.hex_16.hex_ad.Thm_UnitaryProducts_PaperProof_centered_frame_integrand
-- name    : UnitaryProducts.PaperProof.centered_frame_integrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:24.340183+00:00
-- url     : https://prove2.me/theorems/16adffc1-ca58-5cb0-8847-5e5fe2a8bff3
-- title:
--   Paper Proof: centered frame integrand
-- statement:
--   The displayed centered frame integrand: scalar phases cancel, and
--   conjugating a scalar identity leaves the same scalar identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L280-L289
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L280-L289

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

theorem UnitaryProducts.PaperProof.centered_frame_integrand (K G V : 𝕄) (f g θ : ℝ)
    (hV : star V * V = 1) :
    star (Complex.exp ((θ : ℂ) * I) • V) *
        ((K - (f : ℂ) • (1 : 𝕄)) - (G - (g : ℂ) • (1 : 𝕄))) *
        (Complex.exp ((θ : ℂ) * I) • V) =
      star V * (K - G) * V - ((f - g : ℝ) : ℂ) • (1 : 𝕄) := by sorry
