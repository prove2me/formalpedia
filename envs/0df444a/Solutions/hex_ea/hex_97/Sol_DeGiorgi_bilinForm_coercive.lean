-- Prove2me | solution 1 for DeGiorgi.bilinForm_coercive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:52:13.693962+00:00
-- url     : https://prove2.me/submissions/7974eefe-d83c-4b9e-8f8c-3826983202f4

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_3c.hex_fa.Thm_DeGiorgi_integrable_bilinFormIntegrandOfCoeff
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} {u : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) :
    A.lam * ∫ x, ‖hu.weakGrad x‖ ^ (2 : ℕ) ∂(volume.restrict Ω) ≤
      bilinFormOfCoeff A hu hu := by
  let μ : Measure E := volume.restrict Ω
  have hint_int := integrable_bilinFormIntegrandOfCoeff A hu hu
  have hsq_int : Integrable (fun x => ‖hu.weakGrad x‖ ^ (2 : ℕ)) μ := by
    simpa using
      (MeasureTheory.MemLp.integrable_norm_pow (f := hu.weakGrad) (μ := μ)
        hu.weakGrad_memLp (by norm_num : (2 : ℕ) ≠ 0))
  have hleft_int : Integrable (fun x => A.lam * ‖hu.weakGrad x‖ ^ (2 : ℕ)) μ := by
    simpa using hsq_int.const_mul A.lam
  have hcoercive_ae :
      ∀ᵐ x ∂μ, A.lam * ‖hu.weakGrad x‖ ^ (2 : ℕ) ≤
        bilinFormIntegrandOfCoeff A hu hu x := by
    filter_upwards [A.coercive] with x hx
    simpa [bilinFormIntegrandOfCoeff, real_inner_comm] using hx (hu.weakGrad x)
  have hmono :
      ∫ x, A.lam * ‖hu.weakGrad x‖ ^ (2 : ℕ) ∂μ ≤
        ∫ x, bilinFormIntegrandOfCoeff A hu hu x ∂μ := by
    exact integral_mono_ae hleft_int hint_int hcoercive_ae
  simpa [μ] using
    (calc
      A.lam * ∫ x, ‖hu.weakGrad x‖ ^ (2 : ℕ) ∂μ
          = ∫ x, A.lam * ‖hu.weakGrad x‖ ^ (2 : ℕ) ∂μ := by
            rw [integral_const_mul]
      _ ≤ ∫ x, bilinFormIntegrandOfCoeff A hu hu x ∂μ := hmono
      _ = bilinFormOfCoeff A hu hu := by
            simp [bilinFormOfCoeff, μ])
end DeGiorgi
