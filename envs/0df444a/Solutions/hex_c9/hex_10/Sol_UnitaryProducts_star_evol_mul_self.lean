-- Prove2me | solution 1 for UnitaryProducts.star_evol_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:06:21.16939+00:00
-- url     : https://prove2.me/submissions/7642a742-e2a0-42d9-8590-28a9215de00d

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary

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
theorem _root_.solution {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) :
    star (evol G u) * evol G u = 1 :=
  Unitary.star_mul_self_of_mem (evol_mem_unitary hG u)
end UnitaryProducts
