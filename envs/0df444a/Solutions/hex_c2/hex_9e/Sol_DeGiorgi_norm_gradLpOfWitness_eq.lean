-- Prove2me | solution 1 for DeGiorgi.norm_gradLpOfWitness_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:55:22.587425+00:00
-- url     : https://prove2.me/submissions/24371dc6-7048-4111-ad59-7da09dfd4e5e

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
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
    {Ω : Set E} {u : E → ℝ} (hu : MemW1pWitness 2 u Ω) :
    ‖gradLpOfWitness hu‖ =
      (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  let _ := (inferInstance : NeZero d)
  rw [gradLpOfWitness, Lp.norm_toLp]
  rw [MeasureTheory.toReal_eLpNorm hu.weakGrad_memLp.aestronglyMeasurable]
  simpa using
    (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
      (μ := volume.restrict Ω) (f := hu.weakGrad) (p := (2 : ENNReal))
      (by norm_num) (by simp) hu.weakGrad_memLp.aestronglyMeasurable)
end DeGiorgi
