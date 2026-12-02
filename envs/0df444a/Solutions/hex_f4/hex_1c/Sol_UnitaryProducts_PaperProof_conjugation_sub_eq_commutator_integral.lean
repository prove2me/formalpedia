-- Prove2me | solution 1 for UnitaryProducts.PaperProof.conjugation_sub_eq_commutator_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:57.785293+00:00
-- url     : https://prove2.me/submissions/8556fc33-dc03-4897-bcee-2686cf5e31d1

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_87.hex_12.Thm_UnitaryProducts_PaperProof_continuous_centeredConjugation
public import Theorems.hex_a2.hex_ca.Thm_UnitaryProducts_PaperProof_centered_conjugation_hasDerivAt
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (Ω D : 𝕄) (τ : ℝ) :
    evol Ω (-τ) * D * evol Ω τ - D = I • adL Ω (centeredPrimitive Ω D τ) := by
  let f : ℝ → 𝕄 := fun σ ↦ evol Ω (-σ) * D * evol Ω σ
  have hc : Continuous f := continuous_centeredConjugation Ω D
  have hd (σ : ℝ) : HasDerivAt f (I • adL Ω (f σ)) σ :=
    centered_conjugation_hasDerivAt Ω D σ
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ ↦ hd σ) (((adL Ω).continuous.comp hc).const_smul I |>.intervalIntegrable 0 τ)
  rw [intervalIntegral.integral_smul,
    (adL Ω).intervalIntegral_comp_comm (hc.intervalIntegrable 0 τ)] at hFTC
  simpa [f, centeredPrimitive, evol_zero] using hFTC.symm
end UnitaryProducts.PaperProof
