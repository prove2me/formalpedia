-- Prove2me | solution 1 for UnitaryProducts.norm_le_sparsity_mul_of_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:47.629126+00:00
-- url     : https://prove2.me/submissions/abf57e38-3c23-44f1-9c58-171bd7c0c141

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Theorems.hex_1c.hex_3b.Thm_UnitaryProducts_norm_le_maxRowSum
public import Theorems.hex_a1.hex_0d.Thm_UnitaryProducts_maxRowSum_le_sparsity_mul
public import Theorems.hex_4c.hex_54.Thm_UnitaryProducts_norm_entry_le_maxEntryNorm
public import Theorems.hex_b8.hex_97.Thm_UnitaryProducts_maxEntryNorm_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) {s : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ s * c := by
  calc
    ‖A‖ ≤ maxRowSum A := norm_le_maxRowSum hA
    _ ≤ s * (maxEntryNorm A : ℝ) :=
      maxRowSum_le_sparsity_mul (maxEntryNorm A).coe_nonneg hs (norm_entry_le_maxEntryNorm A)
    _ ≤ s * c := mul_le_mul_of_nonneg_left (maxEntryNorm_le hc0 hc) (Nat.cast_nonneg s)
end UnitaryProducts
