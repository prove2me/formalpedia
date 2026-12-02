-- Prove2me | solution 1 for UnitaryProducts.evalCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:03:05.331165+00:00
-- url     : https://prove2.me/submissions/b68a2532-77c2-4757-98dd-e1c2c43c2e0c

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
namespace UnitaryProducts
theorem _root_.solution (v : EuclideanSpace ℂ (Fin d)) (X : 𝕄) :
    evalCLM v X = Matrix.toEuclideanCLM (𝕜 := ℂ) X v := rfl
end UnitaryProducts
