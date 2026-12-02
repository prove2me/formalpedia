-- Prove2me | Theorems.hex_42.hex_ca.Thm_UnitaryProducts_PaperProof_unified_increment_norm_integral_chain
-- name    : UnitaryProducts.PaperProof.unified_increment_norm_integral_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:08:30.497315+00:00
-- url     : https://prove2.me/theorems/42caf744-132d-5733-82fc-b22b48929d27
-- title:
--   Paper Proof: unified increment norm integral chain
-- statement:
--   the affine jump bound in Theorem 4.4: take norms after the exact fundamental-theorem identity,
--   then move the norm inside the integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L46-L53
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/TightFTC.lean#L46-L53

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

theorem UnitaryProducts.PaperProof.unified_increment_norm_integral_chain {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    ‖F b - F a‖ = ‖∫ s in a..b, derivWithin F J s‖ ∧
      ‖∫ s in a..b, derivWithin F J s‖ ≤
        ∫ s in a..b, ‖derivWithin F J s‖ := by sorry
