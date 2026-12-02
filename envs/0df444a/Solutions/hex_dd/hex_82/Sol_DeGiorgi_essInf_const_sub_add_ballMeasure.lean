-- Prove2me | solution 1 for DeGiorgi.essInf_const_sub_add_ballMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:48.825378+00:00
-- url     : https://prove2.me/submissions/a78c81f7-7e3e-4017-abb4-b6d54a7e27db

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_98.hex_70.Thm_DeGiorgi_essInf_add_const_of_bdd
import Theorems.hex_6d.hex_d5.Thm_DeGiorgi_essInf_neg_of_bdd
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
    {u : E → ℝ} {c : E} {r M δ : ℝ}
    (hμ : ballMeasure c r ≠ 0)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u)
    (hneg_bdd_below :
      Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) (fun z => -u z))
    (hneg_bdd_above :
      Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) (fun z => -u z)) :
    essInf (fun z => M - u z + δ) (ballMeasure c r) =
      M - essSup u (ballMeasure c r) + δ := by
  have hneg :
      essInf (fun z => -u z) (ballMeasure c r) = -essSup u (ballMeasure c r) := by
    simpa using
      (essInf_neg_of_bdd
        (μ := ballMeasure c r) hμ
        hu_bdd_below hu_bdd_above hneg_bdd_below hneg_bdd_above)
  have hshift :=
    essInf_add_const_of_bdd
      (μ := ballMeasure c r) hμ (M + δ) hneg_bdd_below hneg_bdd_above
  calc
    essInf (fun z => M - u z + δ) (ballMeasure c r)
        = essInf (fun z => -u z + (M + δ)) (ballMeasure c r) := by
            congr 1
            ext z
            ring
    _ = essInf (fun z => -u z) (ballMeasure c r) + (M + δ) := hshift
    _ = -essSup u (ballMeasure c r) + (M + δ) := by rw [hneg]
    _ = M - essSup u (ballMeasure c r) + δ := by ring
end DeGiorgi
