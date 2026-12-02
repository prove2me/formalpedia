-- Prove2me | solution 1 for UnitaryProducts.norm_sq_sum_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:50.638188+00:00
-- url     : https://prove2.me/submissions/75cc8672-25a8-489d-b215-1e1fdc5010b2

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
variable {ι : Type*} [Fintype ι]
namespace UnitaryProducts
theorem _root_.solution {w : ι → 𝔼} (hw : Orthonormal ℂ w) (c : ι → ℂ) :
    ‖∑ i, c i • w i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, hw.inner_sum c c univ, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
end UnitaryProducts
