-- Prove2me | Theorems.hex_1f.hex_95.Thm_UnitaryProducts_PaperProof_all_sample_width_eventually
-- name    : UnitaryProducts.PaperProof.all_sample_width_eventually
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:07:24.726253+00:00
-- url     : https://prove2.me/theorems/1f95601c-efec-5d8b-b11c-f8c566f40ee4
-- title:
--   Paper Proof: all sample width eventually
-- statement:
--   For fixed positive width and duration, a bounded Hermitian path satisfies
--   all sample-width conditions for every sufficiently large step count.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L90-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformTruncation.lean#L90-L107

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Theorems.hex_24.hex_19.Thm_UnitaryProducts_Paper_walkCubic_sample

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.all_sample_width_eventually (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    {T B w : ℝ} (hT : 0 ≤ T) (hw : 0 < w)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, ‖H s‖ ≤ B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ j : ℕ, ∀ hjN : j ≤ N, ∀ p q,
        T / N * |(hH _ (walkCubic_sample hjN)).eigenvalues p -
          (hH _ (walkCubic_sample hjN)).eigenvalues q| ≤ w := by sorry
