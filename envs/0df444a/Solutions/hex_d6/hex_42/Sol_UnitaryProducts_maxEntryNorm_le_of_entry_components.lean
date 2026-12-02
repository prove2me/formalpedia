-- Prove2me | solution 1 for UnitaryProducts.maxEntryNorm_le_of_entry_components
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:29.944955+00:00
-- url     : https://prove2.me/submissions/9bd24d4d-bc38-4306-89f8-f76591dca88f

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
public import Theorems.hex_b8.hex_97.Thm_UnitaryProducts_maxEntryNorm_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set WithLp
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {A : 𝕄} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i j, |(A i j).re| ≤ δ ∧ |(A i j).im| ≤ δ) :
    (maxEntryNorm A : ℝ) ≤ √2 * δ :=
  maxEntryNorm_le (mul_nonneg (Real.sqrt_nonneg 2) hδ) fun i j ↦
    (Complex.norm_le_sqrt_two_mul_max _).trans
      (mul_le_mul_of_nonneg_left (max_le (he i j).1 (he i j).2) (Real.sqrt_nonneg 2))
end UnitaryProducts
