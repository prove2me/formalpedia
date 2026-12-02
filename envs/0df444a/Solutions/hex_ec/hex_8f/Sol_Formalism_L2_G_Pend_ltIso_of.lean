-- Prove2me | solution 1 for Formalism.L2.G.Pend.ltIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:14:47.84201+00:00
-- url     : https://prove2.me/submissions/27e661d0-69de-47cd-9e41-4b073291767b

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_3f.hex_c2.Thm_Formalism_L2_G_Pend_mem_Wp_iff
import Theorems.hex_6b.hex_20.Thm_Formalism_L2_G_Pend_integralW_iff
import Theorems.hex_fb.hex_61.Thm_Formalism_L2_G_Pend_isUnit_of_norm_eq_one
import Theorems.hex_f7.hex_be.Thm_Formalism_L2_G_Pend_logF_map
import Theorems.hex_8d.hex_a0.Thm_Formalism_L2_G_Pend_cc_logF
import Theorems.hex_07.hex_3f.Thm_Formalism_L2_G_Pend_lg_pt
import Theorems.hex_df.hex_fe.Thm_Formalism_MainNotions_J_cc_logF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (g : G1 p) (hOk : g.Ok) {c : ℂ_[p]} (hc : c ∈ Wp p) (hc1 : ‖c‖ = 1)
    (hΘ : IntegralW (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : MvPowerSeries Unit ℂ_[p]))
    (hΘ1 : ‖PowerSeries.coeff 1 (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : PowerSeries ℂ_[p])‖ = 1) :
    LTIso g := by
  have hex := hOk.2.2.1
  have hinv := hOk.2.2.2
  have hA0 : PowerSeries.constantCoeff (c • Formalism.MainNotions.GL3Theta.logF p) = 0 := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, cc_logF, mul_zero]
  have hAe : (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p : MvPowerSeries Unit ℂ_[p]) = c • Formalism.MainNotions.GL3Theta.logF p :=
    (MvPowerSeries.smul_eq_C_mul _ _).symm
  rw [hAe] at hΘ hΘ1
  obtain ⟨c0, hc0⟩ := (mem_Wp_iff p c).1 hc
  have hu0 : IsUnit c0 := isUnit_of_norm_eq_one (by rw [hc0]; exact hc1)
  obtain ⟨Θ0, hΘ0'⟩ : ∃ Θ0 : PowerSeries (WW p),
      PowerSeries.map (wToC p) Θ0 = PowerSeries.subst (c • Formalism.MainNotions.GL3Theta.logF p) g.ex := (integralW_iff _).1 hΘ
  have hcc : PowerSeries.constantCoeff (PowerSeries.subst (c • Formalism.MainNotions.GL3Theta.logF p) g.ex : PowerSeries ℂ_[p]) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hA0 _ hex
  have hΘ00 : PowerSeries.constantCoeff Θ0 = 0 := by
    apply wToC_injective p
    rw [map_zero, ← hcc, ← hΘ0', ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
  have hΘ01 : IsUnit (PowerSeries.coeff 1 Θ0) := by
    apply isUnit_of_norm_eq_one
    rw [← PowerSeries.coeff_map, hΘ0']
    exact hΘ1
  refine ⟨hu0.unit⁻¹, Θ0.substInvOfIsUnit hΘ01,
    PowerSeries.constantCoeff_substInvOfIsUnit _ _, ?_, ?_⟩
  · rw [PowerSeries.coeff_one_substInvOfIsUnit]
    exact Units.isUnit _
  · set th := Θ0.substInvOfIsUnit hΘ01 with hth
    have hth0 : PowerSeries.constantCoeff th = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ _
    have hT0 : PowerSeries.constantCoeff (PowerSeries.map (wToC p) th) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hth0, map_zero]
    have hT : PowerSeries.HasSubst (PowerSeries.map (wToC p) th) := PowerSeries.HasSubst.of_constantCoeff_zero' hT0

    have h1 : PowerSeries.subst (PowerSeries.map (wToC p) th)
        (PowerSeries.subst (c • Formalism.MainNotions.GL3Theta.logF p) g.ex : PowerSeries ℂ_[p]) = PowerSeries.X := by
      have h2 : PowerSeries.subst th Θ0 = PowerSeries.X :=
        PowerSeries.subst_substInvOfIsUnit_right _ hΘ00 hΘ01
      have h3 := congrArg (PowerSeries.map (wToC p)) h2
      have h3' : PowerSeries.map (wToC p) (PowerSeries.subst th Θ0) =
          PowerSeries.subst (PowerSeries.map (wToC p) th) (PowerSeries.map (wToC p) Θ0) :=
        PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hth0) Θ0
      rw [h3', hΘ0', PowerSeries.map_X] at h3
      exact h3

    have h4 := lg_pt g hex hinv hA0
    have h5 := congrArg (PowerSeries.subst (PowerSeries.map (wToC p) th)) h4
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hcc) hT, h1,
      PowerSeries.X_subst, PowerSeries.subst_smul hT] at h5
    rw [logF_map]
    have hcne : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hc1
      exact zero_ne_one hc1
    have hep : wToC p ((hu0.unit⁻¹ : (WW p)ˣ) : WW p) = c⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hc0]
      nth_rewrite 2 [← hu0.unit_spec]
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hep, h5, ← PowerSeries.smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hcne, one_smul]
end Formalism.L2.G.Pend
