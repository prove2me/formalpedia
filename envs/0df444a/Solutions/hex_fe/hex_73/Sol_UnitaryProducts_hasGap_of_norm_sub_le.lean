-- Prove2me | solution 1 for UnitaryProducts.hasGap_of_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:43.97533+00:00
-- url     : https://prove2.me/submissions/b16ae834-a427-4339-8a31-1a83c2627f1a

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Theorems.hex_12.hex_41.Thm_UnitaryProducts_abs_eigenvalues_sub_le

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
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {m c δ η : ℝ} (hgap : HasGap hA m c δ) (hη : ‖A - B‖ ≤ η) :
    HasGap hB m (c + η) (δ - 2 * η) := by
  intro i
  have key : |(|hA.eigenvalues i - m|) - (|hB.eigenvalues i - m|)| ≤ η :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (by rw [sub_sub_sub_cancel_right]; exact (abs_eigenvalues_sub_le hA hB i).trans hη)
  rw [abs_le] at key
  exact (hgap i).imp (fun h ↦ by linarith [key.1]) (fun h ↦ by linarith [key.2])
end UnitaryProducts
