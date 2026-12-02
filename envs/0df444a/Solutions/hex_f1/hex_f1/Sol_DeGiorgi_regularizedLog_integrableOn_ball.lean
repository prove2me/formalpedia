-- Prove2me | solution 1 for DeGiorgi.regularizedLog_integrableOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:34:18.378823+00:00
-- url     : https://prove2.me/submissions/ba404c5d-c0c3-420a-810b-53e127008e87

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_67.hex_bc.Thm_DeGiorgi_isSupersolution_memW1p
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
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {x₀ : E} {R : ℝ}
    (hsub : Metric.ball x₀ R ⊆ Metric.ball (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (regularizedLogFun (u := u) hε) (Metric.ball x₀ R) volume := by
  let Ω : Set E := Metric.ball (0 : E) 1
  let hw_u : MemW1pWitness 2 u Ω :=
    (isSupersolution_memW1p hsuper).someWitness
  let hw_v : MemW1pWitness 2 (regularizedLogFun (u := u) hε) Ω := by
    simpa [Ω] using regularizedLogWitness (Ω := Ω) Metric.isOpen_ball hu_pos hw_u hε
  letI : IsFiniteMeasure (volume.restrict (Metric.ball x₀ R)) := by
    refine ⟨?_⟩
    simpa using
      (measure_ball_lt_top (μ := volume) (x := x₀) (r := R))
  have hv_memLp_ball :
      MemLp (regularizedLogFun (u := u) hε) 2 (volume.restrict (Metric.ball x₀ R)) :=
    hw_v.memLp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hp : (1 : ENNReal) ≤ 2 := by norm_num
  simpa [IntegrableOn] using hv_memLp_ball.integrable hp
end DeGiorgi
