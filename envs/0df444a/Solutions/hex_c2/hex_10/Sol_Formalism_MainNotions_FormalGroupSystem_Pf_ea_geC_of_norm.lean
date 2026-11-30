-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_geC_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:02:16.708038+00:00
-- url     : https://prove2.me/submissions/59e36025-e168-431c-967a-39bd0d884945

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (Y : Pend X) (E : ea_NormExt Y) {x : Y.Kc} {g : ℝ}
    (h : ‖algebraMap Y.Kc E.K' x‖ ≤ (p : ℝ) ^ (-g)) : Y.geC x g := by
  intro a b _ hab
  rw [← E.ball, map_mul, map_pow, map_zpow₀, map_natCast, norm_mul, norm_pow, norm_zpow, E.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : ‖algebraMap Y.Kc E.K' x‖ ^ b ≤ ((p : ℝ) ^ (-g)) ^ b := pow_le_pow_left₀ (norm_nonneg _) h b
  have h2 : ((p : ℝ) ^ (-g)) ^ b = (p : ℝ) ^ (-g * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  have h3 : ((p : ℝ)⁻¹) ^ (-a) = (p : ℝ) ^ (a : ℝ) := by
    rw [inv_zpow, zpow_neg, inv_inv, Real.rpow_intCast]
  rw [h3]
  calc ‖algebraMap Y.Kc E.K' x‖ ^ b * (p : ℝ) ^ (a : ℝ) ≤ (p : ℝ) ^ (-g * b) * (p : ℝ) ^ (a : ℝ) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp0.le _)
    _ = (p : ℝ) ^ (-g * b + a) := by rw [Real.rpow_add hp0]
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)
end Formalism.MainNotions.FormalGroupSystem.Pf
