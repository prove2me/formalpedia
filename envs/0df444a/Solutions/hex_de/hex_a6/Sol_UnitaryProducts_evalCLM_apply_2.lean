-- Prove2me | solution 2 for UnitaryProducts.evalCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:48.39549+00:00
-- url     : https://prove2.me/submissions/8f02eba9-36ee-4ce9-a26f-fb3b4ef81b12

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem solution (v : EuclideanSpace ℂ (Fin d)) (X : 𝕄) :
    evalCLM v X = Matrix.toEuclideanCLM (𝕜 := ℂ) X v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
