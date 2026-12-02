-- Prove2me | solution 1 for UnitaryProducts.star_truncBitsC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:43.039177+00:00
-- url     : https://prove2.me/submissions/4615432f-a2d5-4f49-a8c8-3761c668a5d8

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_7d.hex_d0.Thm_UnitaryProducts_truncBits_neg

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (k : ℕ) (z : ℂ) : star (truncBitsC k z) = truncBitsC k (star z) := by
  apply Complex.ext <;> simp [truncBitsC, truncBits_neg]
end UnitaryProducts
