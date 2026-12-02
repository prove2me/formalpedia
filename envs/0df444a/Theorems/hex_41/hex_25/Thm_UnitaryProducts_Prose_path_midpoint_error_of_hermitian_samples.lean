-- Prove2me | Theorems.hex_41.hex_25.Thm_UnitaryProducts_Prose_path_midpoint_error_of_hermitian_samples
-- name    : UnitaryProducts.Prose.path_midpoint_error_of_hermitian_samples
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:15.531703+00:00
-- url     : https://prove2.me/theorems/412594c6-996e-58d6-9cf1-785a4d112e61
-- title:
--   Prose: path midpoint error of hermitian samples
-- statement:
--   Section 1: the arbitrary Hermitian sample replacement bound in the
--   paper's normalized path variable and physical evolution time `T`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L80-L95
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L80-L95

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.path_midpoint_error_of_hermitian_samples {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 1)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (n : ℕ) (s : ℕ → ℝ) (hs : (variationCheckpoints H 1 n).2.1 s)
    (G : ℕ → 𝕄) (hG : ∀ j < n, (G j).IsHermitian) :
    ‖pieceProduct (scheduleDuration (fun j ↦ T * s j) n) G n - U T‖ ≤
      T * ((∑ j ∈ Finset.range n, ∫ x in s j..s (j + 1),
        ‖H x - H ((s j + s (j + 1)) / 2)‖) +
      ⨆ j : Fin n, ‖H ((s j + s (j + 1)) / 2) - G j‖) := by sorry
