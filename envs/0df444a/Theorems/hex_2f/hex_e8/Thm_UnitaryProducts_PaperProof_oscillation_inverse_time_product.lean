-- Prove2me | Theorems.hex_2f.hex_e8.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_product
-- name    : UnitaryProducts.PaperProof.oscillation_inverse_time_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:23.186152+00:00
-- url     : https://prove2.me/theorems/2fe847f7-5769-5853-898e-d5ead07a7a9b
-- title:
--   Paper Proof: oscillation inverse time product
-- statement:
--   The comparison after Theorem B as an actual product bound: at most
--   1 + LT²/(2c) equal-cell factors and a bit budget c/T² give error at most 2c/T.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L474-L500
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/OscillationFineSteps.lean#L474-L500

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.oscillation_inverse_time_product {H U : ℝ → 𝕄}
   {T c L : ℝ}
   (hT : 0 < T)
   (hc : 0 < c)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
   (hLip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖H x - H y‖ ≤ L * |x - y|)
    (k σ : ℕ)
   (hsp : ∀ x ∈ Icc (0 : ℝ) 1, RowSparse σ (H x - (truncation k).2.2.1 (H x)))
    (hk : Real.sqrt 2 * σ * ((2 : ℝ) ^ k)⁻¹ ≤ c / T ^ 2) :
    let n := max 1 ⌈L * T ^ 2 / (2 * c)⌉₊
    let s := fun j : ℕ ↦ (j : ℝ) / n
    IsCheckpointPartition n s ∧ (n : ℝ) ≤ 1 + L * T ^ 2 / (2 * c) ∧
      ‖midpointProductOver ((truncation k).2.2.2 H) T n s - U T‖ ≤ 2 * c / T := by sorry
