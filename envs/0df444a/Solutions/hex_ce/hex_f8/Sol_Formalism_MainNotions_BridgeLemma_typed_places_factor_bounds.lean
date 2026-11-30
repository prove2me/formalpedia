-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.typed_places_factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:21:36.209262+00:00
-- url     : https://prove2.me/submissions/5ed5cb80-cf0b-4eba-bd64-0282812bee96

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_d1.hex_52.Thm_Formalism_MainNotions_BridgeLemma_q_one_le_f
import Theorems.hex_f7.hex_f7.Thm_Formalism_MainNotions_BridgeLemma_q_g_ge
import Theorems.hex_99.hex_76.Thm_Formalism_MainNotions_BridgeLemma_typed_factor_split_of_data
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 : ℝ} (hH : FrobeniusProjectedBounds.Hyp D large₂ C' Cl Cg cb Cu cT CT C0) :
    0 ≤ f3G D ∧ f3G D ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hg1, _, hg2, _⟩ := hH.1
  have e := typed_factor_split_of_data D hH.2.1
  unfold HostFactorProductPowerIdentity at e
  rw [e, Fin.prod_univ_two]
  have hf := q_one_le_f D
  have a1 := q_g_ge D large₂ hg1
  have a2 := q_g_ge D large₂ hg2
  have p1 : (0 : ℝ) < D.host.g 0 := by linarith
  have p2 : (0 : ℝ) < D.host.g 1 := by linarith
  refine ⟨by positivity, ?_⟩
  have b1 : 1 + 3 / (D.host.g 0 : ℝ) ≤ Real.exp (3 / (D.host.g 0 : ℝ)) := by
    have := Real.add_one_le_exp (3 / (D.host.g 0 : ℝ)); linarith
  have b2 : 1 + 3 / (D.host.g 1 : ℝ) ≤ Real.exp (3 / (D.host.g 1 : ℝ)) := by
    have := Real.add_one_le_exp (3 / (D.host.g 1 : ℝ)); linarith
  have b3 : (1 + 3 / (D.host.g 0 : ℝ)) * (1 + 3 / (D.host.g 1 : ℝ)) ≤
      Real.exp (3 / (D.host.g 0 : ℝ) + 3 / (D.host.g 1 : ℝ)) := by
    rw [Real.exp_add]
    exact mul_le_mul b1 b2 (by positivity) (Real.exp_pos _).le
  have c1 : (D.R.f : ℝ) * (3 / (D.host.g 0 : ℝ)) ≤ 3 / 10 := by
    rw [mul_div_assoc', div_le_div_iff₀ p1 (by norm_num)]; linarith
  have c2 : (D.R.f : ℝ) * (3 / (D.host.g 1 : ℝ)) ≤ 3 / 10 := by
    rw [mul_div_assoc', div_le_div_iff₀ p2 (by norm_num)]; linarith
  calc ((1 + 3 / (D.host.g 0 : ℝ)) * (1 + 3 / (D.host.g 1 : ℝ))) ^ D.R.f
      ≤ (Real.exp (3 / (D.host.g 0 : ℝ) + 3 / (D.host.g 1 : ℝ))) ^ D.R.f :=
        pow_le_pow_left₀ (by positivity) b3 _
    _ = Real.exp ((D.R.f : ℝ) * (3 / (D.host.g 0 : ℝ) + 3 / (D.host.g 1 : ℝ))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.2
        have := Real.log_two_gt_d9
        rw [mul_add]; linarith
    _ = 2 := Real.exp_log (by norm_num)
end Formalism.MainNotions.BridgeLemma
