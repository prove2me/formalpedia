-- Prove2me | solution 1 for DeGiorgi.integrableOn_posPart_pow_of_integrableOn_abs_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:53:05.845022+00:00
-- url     : https://prove2.me/submissions/9959cebf-eaa1-48dc-94e9-44797103cbe8

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Theorems.hex_fe.hex_31.Thm_DeGiorgi_abs_posPart_rpow_le_abs_rpow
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {s : Set E} {u : E → ℝ} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hu_aesm : AEStronglyMeasurable u (volume.restrict s))
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) s volume) :
    IntegrableOn (fun z => |max (u z) 0| ^ p₀) s volume := by
  rw [IntegrableOn] at hInt ⊢
  refine Integrable.mono' hInt ?_ ?_
  · exact
      (continuous_id.rpow_const (fun x : ℝ => Or.inr hp₀.le)).comp_aestronglyMeasurable <|
        (continuous_max.comp_aestronglyMeasurable (hu_aesm.prodMk aestronglyMeasurable_const)).norm
  · filter_upwards with x
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
      abs_posPart_rpow_le_abs_rpow (u := u) hp₀ x
end DeGiorgi
