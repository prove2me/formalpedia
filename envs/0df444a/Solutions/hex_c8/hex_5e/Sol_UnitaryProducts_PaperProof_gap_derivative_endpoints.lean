-- Prove2me | solution 1 for UnitaryProducts.PaperProof.gap_derivative_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:01.374511+00:00
-- url     : https://prove2.me/submissions/91bfbad1-26d1-4ec3-81cb-92e2abded491

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_9c.hex_25.Def_UnitaryProducts_PaperProof_GapAdapted

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Real Set Matrix MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution (D : 𝕄) {Γ u : ℝ → ℝ} {p cp : ℝ}
    (hcp : 0 ≤ cp) (hΓ0 : 0 ≤ Γ 0) (hΓ1 : 0 ≤ Γ 1)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    ‖(cp * Γ (u 0) ^ p) • D‖ + ‖(cp * Γ (u 1) ^ p) • D‖ =
      cp * ‖D‖ * (Γ 0 ^ p + Γ 1 ^ p) := by
  rw [hu0, hu1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hcp (Real.rpow_nonneg hΓ0 _)),
    abs_of_nonneg (mul_nonneg hcp (Real.rpow_nonneg hΓ1 _))]
  ring
end UnitaryProducts.PaperProof
