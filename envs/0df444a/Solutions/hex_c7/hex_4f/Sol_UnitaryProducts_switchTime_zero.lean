-- Prove2me | solution 1 for UnitaryProducts.switchTime_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:47.031917+00:00
-- url     : https://prove2.me/submissions/d8483f5e-1d22-4444-b3ca-cd1be896d890

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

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
theorem _root_.solution (τ : ℕ → ℝ) : switchTime τ 0 = 0 := by simp [switchTime]
end UnitaryProducts
