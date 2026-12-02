-- Prove2me | Theorems.hex_31.hex_95.Thm_UnitaryProducts_PaperProof_unified_mesh_norm_integrals_le
-- name    : UnitaryProducts.PaperProof.unified_mesh_norm_integrals_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:52.85384+00:00
-- url     : https://prove2.me/theorems/3195218e-1506-5a92-b8a3-1d3ef2dc515b
-- title:
--   Paper Proof: unified mesh norm integrals le
-- statement:
--   the C² jump bound in Theorem 4.6: move each norm inside its cell integral and join the
--   adjacent cells, obtaining one integral of the derivative norm.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L90-L119
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L90-L119

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.unified_mesh_norm_integrals_le {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T,
      ‖∫ s in (j : ℝ) / T..((j : ℝ) + 1) / T, derivWithin F J s‖) ≤
      ∫ s in (0 : ℝ)..1, ‖derivWithin F J s‖ := by sorry
