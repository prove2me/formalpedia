-- Prove2me | solution 1 for UnitaryProducts.norm_evol_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:51.998332+00:00
-- url     : https://prove2.me/submissions/73ec8b52-c18f-4fbb-b3f9-4ba5473cb62f

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_71.hex_01.Thm_UnitaryProducts_norm_le_one_of_star_mul_self
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self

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
theorem _root_.solution {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) : ‖evol G u‖ ≤ 1 :=
  norm_le_one_of_star_mul_self (star_evol_mul_self hG u)
end UnitaryProducts
