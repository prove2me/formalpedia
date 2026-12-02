-- Prove2me | solution 1 for UnitaryProducts.solvesSchrodinger_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:04.389283+00:00
-- url     : https://prove2.me/submissions/b437f62e-18c3-460e-a6d6-4826f830e989

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol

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
theorem _root_.solution (G : 𝕄) (a b : ℝ) :
    SolvesSchrodinger (fun _ ↦ G) (evol G) a b := fun s _ ↦ by
  simpa [smul_mul_assoc] using (hasDerivAt_evol G s).hasDerivWithinAt
end UnitaryProducts
