-- Prove2me | solution 1 for DeGiorgi.moserDecayRatio_weighted_sum_le_tsum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:53:39.847167+00:00
-- url     : https://prove2.me/submissions/5a3c4b97-6f40-4c54-aa77-fabea95e0e77

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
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
    (hd : 2 < (d : ℝ)) (n : ℕ) :
    Finset.sum (Finset.range n) (fun i => (i : ℝ) * moserDecayRatio d ^ i) ≤
      ∑' i : ℕ, (i : ℝ) * moserDecayRatio d ^ i := by
  have hq_nonneg : 0 ≤ moserDecayRatio d :=
    moserDecayRatio_nonneg (d := d) hd
  have hq_lt_one : moserDecayRatio d < 1 :=
    moserDecayRatio_lt_one (d := d) hd
  have hq_norm_lt_one : ‖moserDecayRatio d‖ < 1 := by
    simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt_one
  have hsumm :
      Summable (fun i : ℕ => (i : ℝ) * moserDecayRatio d ^ i) := by
    simpa [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hq_norm_lt_one)
  exact hsumm.sum_le_tsum (s := Finset.range n) (by
    intro i hi
    positivity)
end DeGiorgi
