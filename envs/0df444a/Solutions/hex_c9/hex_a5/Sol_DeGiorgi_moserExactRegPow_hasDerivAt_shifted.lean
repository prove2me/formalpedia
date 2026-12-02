-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_hasDerivAt_shifted
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:31.861601+00:00
-- url     : https://prove2.me/submissions/60393a1e-22c2-4657-a157-81e3923bc1ce

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_a6.hex_a1.Thm_DeGiorgi_moserExactRegPow_eq_shifted_of_nonneg_le_N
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
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    HasDerivAt (moserExactRegPow ε N p)
      ((p / 2) * (ε + t) ^ (p / 2 - 1)) t := by
  have hloc :
      moserExactRegPow ε N p =ᶠ[nhds t]
        fun y : ℝ => (ε + y) ^ (p / 2) - ε ^ (p / 2) := by
    filter_upwards [Ioo_mem_nhds ht0 htN] with y hy
    rw [moserExactRegPow_eq_shifted_of_nonneg_le_N (ε := ε) (N := N) (p := p) hε hy.1.le hy.2.le]
  have hbase :
      HasDerivAt (fun y : ℝ => (ε + y) ^ (p / 2) - ε ^ (p / 2))
        ((p / 2) * (ε + t) ^ (p / 2 - 1)) t := by
    have hbase0 :
        HasDerivAt (fun y : ℝ => (ε + y) ^ (p / 2))
          (((p / 2) * (ε + t) ^ (p / 2 - 1)) * 1) t := by
      simpa using
        (((hasDerivAt_id t).const_add ε).rpow_const
          (p := p / 2) (Or.inl (by linarith : ε + t ≠ 0)))
    simpa [one_mul] using hbase0.sub_const (ε ^ (p / 2))
  exact hbase.congr_of_eventuallyEq hloc
end DeGiorgi
