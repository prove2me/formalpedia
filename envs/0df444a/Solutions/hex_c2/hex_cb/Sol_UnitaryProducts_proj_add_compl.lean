-- Prove2me | solution 1 for UnitaryProducts.proj_add_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:42.021749+00:00
-- url     : https://prove2.me/submissions/86822216-60ef-45e4-8f9a-a6b08f27dcf8

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
public import Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical
namespace UnitaryProducts
theorem _root_.solution (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    proj b ev S x + proj b ev Sᶜ x = x :=
  ext_basis b fun j ↦ by
    rw [inner_add_right, inner_proj, inner_proj]; by_cases h : ev j ∈ S <;> simp [h]
end UnitaryProducts
