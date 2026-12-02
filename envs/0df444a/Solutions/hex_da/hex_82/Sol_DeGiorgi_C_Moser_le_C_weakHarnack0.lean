-- Prove2me | solution 1 for DeGiorgi.C_Moser_le_C_weakHarnack0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:53:37.709758+00:00
-- url     : https://prove2.me/submissions/040d3430-14f0-4d46-adc6-118dc567ebc6

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_15.hex_41.Thm_DeGiorgi_moserDecayRatio_lt_one
import Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
import Theorems.hex_ff.hex_e5.Thm_DeGiorgi_one_le_C_Moser
import Theorems.hex_d2.hex_c1.Thm_DeGiorgi_one_le_moserChi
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
theorem _root_.solution :
    C_Moser d ≤ C_weakHarnack0 d := by
  by_cases hd : 2 < (d : ℝ)
  · simp [C_weakHarnack0, hd]
    have hq_nonneg : 0 ≤ moserDecayRatio d :=
      moserDecayRatio_nonneg (d := d) hd
    have hq_lt_one : moserDecayRatio d < 1 :=
      moserDecayRatio_lt_one (d := d) hd
    have hq_norm_lt_one : ‖moserDecayRatio d‖ < 1 := by
      simpa [Real.norm_of_nonneg hq_nonneg] using hq_lt_one
    have hexp_nonneg :
        0 ≤ ∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n := by
      exact tsum_nonneg fun n => mul_nonneg (by exact_mod_cast Nat.zero_le n) (pow_nonneg hq_nonneg n)
    have hbase_ge_one : 1 ≤ moserChi d ^ 2 := by
      exact one_le_pow₀ (one_le_moserChi (d := d) hd)
    have hfactor_ge_one :
        1 ≤ (moserChi d ^ 2) ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n) := by
      exact Real.one_le_rpow hbase_ge_one hexp_nonneg
    have hCMoser_nonneg : 0 ≤ C_Moser d := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_Moser (d := d))
    calc
      C_Moser d = C_Moser d * 1 := by ring
      _ ≤ C_Moser d * (moserChi d ^ 2) ^ (∑' n : ℕ, (n : ℝ) * moserDecayRatio d ^ n) := by
          exact mul_le_mul_of_nonneg_left hfactor_ge_one hCMoser_nonneg
  · simp [C_weakHarnack0, hd]
end DeGiorgi
