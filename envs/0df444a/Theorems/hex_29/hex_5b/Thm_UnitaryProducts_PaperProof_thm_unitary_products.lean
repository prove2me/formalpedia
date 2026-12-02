-- Prove2me | Theorems.hex_29.hex_5b.Thm_UnitaryProducts_PaperProof_thm_unitary_products
-- name    : UnitaryProducts.PaperProof.thm_unitary_products
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:58.639679+00:00
-- url     : https://prove2.me/theorems/295bbff3-d448-50ae-89d4-6ec058f70ee3
-- title:
--   Paper Proof: thm unitary products
-- statement:
--   **Theorem 4.6** (`cor:walks`): the unitary-family comparison with the
--   constants of Appendix B and multiplier of Definition 4.1. The bound compares the
--   rounded and continuous evolutions, identifies the rounded endpoint with the phased
--   unitary product, and gives inverse-cube growth for all three coefficients.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L358-L392
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean#L358-L392

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.thm_unitary_products [NeZero d] (T : ℕ) (hT : 0 < T)
    (H : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H) {w : ℝ}
    (hw : w < 2 * π) (hcH : ContDiffOn ℝ 2 H (Icc (0 : ℝ) 1))
    (hwidth : HasWidth H w) :
    let W := fun s ↦ evol (H s) 1
    let κ : ℝ → ℝ := fun x ↦ if x = 0 then 1 else (x / 2) / Real.sin (x / 2)
    ‖roundedEvolution H T T - evolution H T T‖ ≤ walkEnergy w W / T ∧
    HasInverseCubeGrowth (fun x ↦ cellConstant x * κ x) ∧
    HasInverseCubeGrowth (fun x ↦ (1 / 24 + frameMult x) * κ x) ∧
    HasInverseCubeGrowth paperWalkSquare ∧
    roundedEvolution H T T =
      evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2)) := by sorry
