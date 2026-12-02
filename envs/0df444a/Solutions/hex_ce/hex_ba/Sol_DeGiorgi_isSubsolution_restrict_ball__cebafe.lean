-- Prove2me | solution 1 for DeGiorgi.isSubsolution_restrict_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:36:23.165151+00:00
-- url     : https://prove2.me/submissions/e464fcef-e58a-46b2-8b85-ed45e30e2f5a

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_40.hex_79.Thm_DeGiorgi_bilinFormOfCoeff_eq_left
import Theorems.hex_a1.hex_5a.Thm_DeGiorgi_bilinForm_ball_restrict_eq_zeroExtend
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_15.hex_2b.Thm_DeGiorgi_memH01_indicator_ball_of_closedBall_subset
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω)
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d Ω} {u : E → ℝ}
    (hsub : Metric.closedBall c r ⊆ Ω)
    (hu : IsSubsolution A u) :
    IsSubsolution (A.restrict (Metric.ball_subset_closedBall.trans hsub)) u := by
  rcases hu with ⟨hu_mem, hu_sub⟩
  let huw : MemW1pWitness 2 u Ω := MemW1p.someWitness hu_mem
  refine ⟨(huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)).memW1p, ?_⟩
  intro hu' φ hφ0 hφ hφ_nonneg
  have hφ0_big :
      MemH01 ((Metric.ball c r).indicator φ) Ω :=
    memH01_indicator_ball_of_closedBall_subset (d := d) hΩ hr hsub hφ0
  let hφBig : MemW1pWitness 2 ((Metric.ball c r).indicator φ) Ω :=
    ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ
  have hbig :
      bilinFormOfCoeff A huw hφBig ≤ 0 := by
    exact hu_sub huw _ hφ0_big hφBig (by
      intro x
      by_cases hx : x ∈ Metric.ball c r
      · simpa [hx] using hφ_nonneg x
      · simp [hx])
  calc
    bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub)) hu' hφ
      = bilinFormOfCoeff (A.restrict (Metric.ball_subset_closedBall.trans hsub))
          (huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ := by
            exact bilinFormOfCoeff_eq_left Metric.isOpen_ball
              (A.restrict (Metric.ball_subset_closedBall.trans hsub)) hu'
              (huw.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)) hφ
    _ = bilinFormOfCoeff A huw (ballIndicatorWitnessOn (d := d) hΩ hφ0 hφ) := by
          exact bilinForm_ball_restrict_eq_zeroExtend (d := d) hΩ A hr hsub huw hφ0 hφ
    _ ≤ 0 := hbig
end DeGiorgi
