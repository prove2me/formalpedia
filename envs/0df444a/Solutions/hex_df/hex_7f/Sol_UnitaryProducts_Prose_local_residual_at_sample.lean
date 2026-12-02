-- Prove2me | solution 1 for UnitaryProducts.Prose.local_residual_at_sample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:04.995158+00:00
-- url     : https://prove2.me/submissions/8497dbbd-bc1e-42fd-b1c3-e256f7ec81df

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Theorems.hex_56.hex_03.Thm_UnitaryProducts_Prose_local_commutator_split

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (K K₀ Y Yd : 𝕄) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      (K - K₀) - (Yd + I • (K₀ * Y - Y * K₀)) - I • ((K - K₀) * Y) := by
  rw [local_commutator_split K K₀ Y, smul_add]
  abel
end UnitaryProducts.Prose
