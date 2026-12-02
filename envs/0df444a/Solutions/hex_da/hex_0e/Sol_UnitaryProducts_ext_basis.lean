-- Prove2me | solution 1 for UnitaryProducts.ext_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:10:22.856648+00:00
-- url     : https://prove2.me/submissions/29a0de06-f7e9-449d-b49f-5fb0e0a5287d

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta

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
theorem _root_.solution {x y : (EuclideanSpace ℂ (Fin d))} (h : ∀ j, ⟪b j, x⟫_ℂ = ⟪b j, y⟫_ℂ) : x = y :=
    by rw [← b.sum_repr' x, ← b.sum_repr' y]; simp only [h]
end UnitaryProducts
