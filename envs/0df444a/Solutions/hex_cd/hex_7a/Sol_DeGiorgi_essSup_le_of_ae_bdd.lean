-- Prove2me | solution 1 for DeGiorgi.essSup_le_of_ae_bdd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:05.556539+00:00
-- url     : https://prove2.me/submissions/79b050a1-2cf9-4e48-908c-dfcbf6abe05f

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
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
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E} (hμ : μ ≠ 0)
    {u : E → ℝ} {K C : ℝ}
    (hlow : ∀ᵐ x ∂ μ, K ≤ u x)
    (hupp : ∀ᵐ x ∂ μ, u x ≤ C) :
    essSup u μ ≤ C := by
  rw [essSup_eq_sInf]
  refine csInf_le ?_ ?_
  · refine ⟨K, ?_⟩
    intro b hb
    by_contra hKb
    have hb_lt : b < K := lt_of_not_ge hKb
    have hlt : ∀ᵐ x ∂ μ, b < u x := by
      filter_upwards [hlow] with x hx
      linarith
    have hb_ae : ∀ᵐ x ∂ μ, ¬ b < u x := by
      change μ {x | b < u x} = 0 at hb
      rw [ae_iff]
      simpa using hb
    have hfalse : ∀ᵐ x ∂ μ, False := by
      filter_upwards [hlt, hb_ae] with x hx hx'
      exact hx' hx
    rw [ae_iff] at hfalse
    have hzero : μ Set.univ = 0 := by
      simpa using hfalse
    exact hμ (Measure.measure_univ_eq_zero.mp hzero)
  · change μ {x | C < u x} = 0
    simpa [ae_iff, not_lt] using hupp
end DeGiorgi
