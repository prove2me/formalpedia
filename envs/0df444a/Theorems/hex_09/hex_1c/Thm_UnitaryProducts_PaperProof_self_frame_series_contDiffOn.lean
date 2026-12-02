-- Prove2me | Theorems.hex_09.hex_1c.Thm_UnitaryProducts_PaperProof_self_frame_series_contDiffOn
-- name    : UnitaryProducts.PaperProof.self_frame_series_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:58.459485+00:00
-- url     : https://prove2.me/theorems/091c85c7-996f-5edf-b91e-93f72dc91a4a
-- title:
--   Paper Proof: self frame series cont Diff On
-- statement:
--   The `C¹` conclusion of Lemma A.3 follows from the general series theorem
--   with the `C¹` paths `Ω` and `Ω'`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformDerivativeSeries.lean#L39-L50
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformDerivativeSeries.lean#L39-L50

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.self_frame_series_contDiffOn [NeZero d] {Ω : ℝ → 𝕄} {w : ℝ}
    (hw : w < 2 * π)
    (hΩ : IsTimeDepHamiltonian Ω)
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 2 Ω (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 1 (fun s ↦ frameOp (Ω s) (derivWithin Ω (Icc (0 : ℝ) 1) s))
      (Icc (0 : ℝ) 1) := by sorry
