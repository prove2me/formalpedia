-- Prove2me | Theorems.hex_06.hex_f4.Thm_UnitaryProducts_PaperProof_cor_unit_transfer
-- name    : UnitaryProducts.PaperProof.cor_unit_transfer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:16:22.951707+00:00
-- url     : https://prove2.me/theorems/06f45cb9-b771-5ba1-9474-1af1222def5f
-- title:
--   Paper Proof: cor unit transfer
-- statement:
--   Centered transfer auxiliary: both centered comparison bounds
--   transfer to projectors commuting with the exact endpoint Hamiltonians,
--   with the exact sample-error sum included in the centered comparison.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L623-L670
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformConsequences.lean#L623-L670

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 1200000

theorem UnitaryProducts.PaperProof.cor_unit_transfer (w : ℝ) (hw : w < 2 * π) :
    let Nf : ℝ → ℝ := fun x ↦ ∑' n : ℕ+, 2 / (4 * π ^ 2 * (n : ℝ) ^ 2 - x ^ 2)
    ∃ c₀ c₁ : ℝ,
    (c₀ = Nf w - Nf (w / 2) / 2 ∧ c₁ = c₀ / 4 + 1 / 64) ∧
    ∀ (H U : ℝ → 𝕄) (T : ℕ) (_ : 0 < T)
      (hH : IsTimeDepHamiltonian H)
      (_ : ContDiffOn ℝ 1 H (Icc (0 : ℝ) 1))
      (_ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖derivWithin H (Icc (0 : ℝ) 1) t - derivWithin H (Icc (0 : ℝ) 1) s‖ ≤ M * |t - s|)
      (_ : ∀ j : ℕ, ∀ hjN : j ≤ T, ∀ p q,
        |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w)
      (_ : IsEvolution (fun t ↦ H (t / T)) U 0 T)
      (F : ℝ → ℝ) (_ : ∀ x, F (-x) = -F x)
      (P Q : 𝕄) (_ : IsStarProjection P) (_ : IsStarProjection Q)
      (_ : Commute P (H 0))
      (_ : Commute Q (H 1)),
      let A := fun s ↦ scalarEntryMap F (H s)
      let ε := ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖
      let Hd := derivWithin H (Icc (0 : ℝ) 1)
      let Yb : ℝ → 𝕄 := fun s ↦ frameOp (H s) (Hd s)
      let J := ∑ j ∈ Finset.range T, ‖Yb (((j : ℝ) + 1) / T) - Yb ((j : ℝ) / T)‖
      let L := unitCenteredNorm Hd
      let M := unitLip Hd
      |‖(1 - Q) * (unitProduct A T).1 * P‖ -
        ‖(1 - Q) * U T * P‖| ≤
        (1 / T : ℝ) * (2 * c₀ * L + (1 / 24 + Nf w) * M + (c₁ + 2 * deriv Nf w) * L ^ 2) + ε ∧
      |‖(1 - Q) * (unitProduct A T).1 * P‖ -
        ‖(1 - Q) * U T * P‖| ≤
        (1 / T : ℝ) * (2 * c₀ * L + (1 / 24) * M + (c₁) * L ^ 2 + J) + ε := by sorry
