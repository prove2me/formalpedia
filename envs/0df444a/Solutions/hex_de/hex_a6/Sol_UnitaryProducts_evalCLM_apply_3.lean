-- Prove2me | solution 3 for UnitaryProducts.evalCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:28.853701+00:00
-- url     : https://prove2.me/submissions/5b17ade0-acac-4f6a-9c49-83bcb4045e95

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
