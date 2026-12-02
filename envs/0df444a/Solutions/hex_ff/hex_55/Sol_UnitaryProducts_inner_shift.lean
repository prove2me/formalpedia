-- Prove2me | solution 1 for UnitaryProducts.inner_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:06.083889+00:00
-- url     : https://prove2.me/submissions/23a26a8c-01a5-4372-87cb-40fa80c4dc47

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
variable {T : (EuclideanSpace ℂ (Fin d)) →L[ℂ] (EuclideanSpace ℂ (Fin d))}
open Classical
namespace UnitaryProducts
theorem _root_.solution {m : ℝ} (hT : IsDiag b ev T) (j : Fin d) (v : (EuclideanSpace ℂ (Fin d))) :
    ⟪b j, (T - (m : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))) v⟫_ℂ = ((ev j - m :
      ℝ) : ℂ) * ⟪b j, v⟫_ℂ := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hT j v]
  push_cast; ring
end UnitaryProducts
