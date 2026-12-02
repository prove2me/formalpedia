-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_finite_integral_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:31.829782+00:00
-- url     : https://prove2.me/submissions/c87a1dc0-09e1-416b-8400-2802b51164aa

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_42.hex_ca.Thm_UnitaryProducts_PaperProof_unified_increment_norm_integral_chain

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution (T : ℕ) (F : ℕ → ℝ → E) (a b : ℕ → ℝ)
    (hF : ∀ j < T, ContDiffOn ℝ 1 (F j) J)
    (ha : ∀ j < T, a j ∈ J) (hb : ∀ j < T, b j ∈ J)
    (hab : ∀ j < T, a j ≤ b j) :
    (∑ j ∈ Finset.range T, ‖F j (b j) - F j (a j)‖) =
      (∑ j ∈ Finset.range T, ‖∫ s in a j..b j, derivWithin (F j) J s‖) ∧
    (∑ j ∈ Finset.range T, ‖∫ s in a j..b j, derivWithin (F j) J s‖) ≤
      ∑ j ∈ Finset.range T, ∫ s in a j..b j, ‖derivWithin (F j) J s‖ := by
  have hcell (j : ℕ) (hj : j < T) :=
    unified_increment_norm_integral_chain (hF j hj) (ha j hj) (hb j hj) (hab j hj)
  exact ⟨Finset.sum_congr rfl (fun j hj ↦ (hcell j (Finset.mem_range.mp hj)).1),
    Finset.sum_le_sum (fun j hj ↦ (hcell j (Finset.mem_range.mp hj)).2)⟩
end UnitaryProducts.PaperProof
