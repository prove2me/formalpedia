-- Prove2me | solution 1 for UnitaryProducts.Paper.entry_truncation_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:36.860257+00:00
-- url     : https://prove2.me/submissions/35d4289d-9602-4e4b-abf3-6a769f17ec35

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Theorems.hex_66.hex_b4.Thm_UnitaryProducts_Paper_truncation_bits
public import Theorems.hex_89.hex_61.Thm_UnitaryProducts_norm_le_sparsity_mul_maxEntryNorm
public import Theorems.hex_52.hex_8c.Thm_UnitaryProducts_truncBits_eq_self_iff


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.Paper
theorem _root_.solution (k : ℕ) :
    ((∀ x, (truncation (d := d) k).1 (-x) = -(truncation (d := d) k).1 x) ∧
      ∀ x, (truncation (d := d) k).1 x = x ↔ ∃ m : ℤ, x = m / 2 ^ k) ∧
    (∀ (H : ℝ → 𝕄) (T : ℝ), ∀ t ∈ Icc 0 T, ∀ i j,
      |UnitaryProducts.truncBits k (H t i j).re-(H t i j).re| ≤ ((2:ℝ)^k)⁻¹ ∧
      |UnitaryProducts.truncBits k (H t i j).im-(H t i j).im| ≤ ((2:ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄), A.IsHermitian →
      ((truncation k).2.2.1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (truncation k).2.2.1 A i j = 0) ∧
      (sparsity 1 (A-(truncation k).2.2.1 A)).2 ≤
        Real.sqrt 2 * ((2 : ℝ)^k)⁻¹) ∧
    (∀ (A : 𝕄) (s : ℕ), A.IsHermitian →
      UnitaryProducts.RowSparse s (A-(truncation k).2.2.1 A) →
      ‖A-(truncation k).2.2.1 A‖ ≤ Real.sqrt 2*s*((2:ℝ)^k)⁻¹) := by
  obtain ⟨hodd, hcomp, hpoint, -, -⟩ := truncation_bits (d := d) k
  refine ⟨⟨hodd, UnitaryProducts.truncBits_eq_self_iff k⟩, hcomp, hpoint, fun A s hA hs ↦ ?_⟩
  -- (ii): the Schur test for the Hermitian error, whose rows have at most `s` nonzero entries,
  -- and the internal max-entry bound.
  exact (UnitaryProducts.norm_le_sparsity_mul_maxEntryNorm (hA.sub (hpoint A hA).1) hs).trans
    ((mul_le_mul_of_nonneg_left (hpoint A hA).2.2 (Nat.cast_nonneg s)).trans_eq (by ring))
end UnitaryProducts.Paper
