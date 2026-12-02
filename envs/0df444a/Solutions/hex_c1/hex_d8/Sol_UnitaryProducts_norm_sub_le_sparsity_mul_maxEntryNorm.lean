-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_sparsity_mul_maxEntryNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:17:25.738174+00:00
-- url     : https://prove2.me/submissions/4a105559-5ae9-4e87-b0e4-77b4ccfca41f

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
public import Theorems.hex_89.hex_61.Thm_UnitaryProducts_norm_le_sparsity_mul_maxEntryNorm
public import Theorems.hex_7c.hex_cb.Thm_UnitaryProducts_rowSparse_entry_replacement


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set WithLp
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} {s : ℕ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hs : RowSparse s A)
    (hz : ∀ i j, A i j = 0 → B i j = 0) :
    ‖A - B‖ ≤ s * (maxEntryNorm (A - B) : ℝ) :=
  norm_le_sparsity_mul_maxEntryNorm (hA.sub hB) (rowSparse_entry_replacement hs hz).2
end UnitaryProducts
