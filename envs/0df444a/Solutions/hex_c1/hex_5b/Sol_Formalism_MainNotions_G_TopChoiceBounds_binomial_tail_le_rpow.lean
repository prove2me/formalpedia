-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.binomial_tail_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:34:38.71968+00:00
-- url     : https://prove2.me/submissions/3d8b205f-6641-4f2e-ad16-ec64499bdba2

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_84.hex_23.Thm_Formalism_MainNotions_G_TopChoiceBounds_binomial_tail_le_exp_bound
import Theorems.hex_48.hex_b4.Thm_Formalism_MainNotions_G_TopChoiceBounds_scale_rpow_eq_exp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (s : Scale) : binUpper (Gp s) s.delta1 (N1 s - 1) ≤ s.x ^ (-(hG s + 3)) := by
  have hδ0 := J.delta1_pos s
  have hδ1 := J.delta1_le_one s
  have hu : 0 < goodU s.delta1 := by
    unfold goodU
    exact Nat.ceil_pos.2 (by positivity)
  have hG0 : 0 < Gp s := by
    unfold Gp goodG' goodEll
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hu)
  have hGr : (0 : ℝ) < Gp s := by exact_mod_cast hG0
  set N : ℕ := ⌈max (6 * Real.exp 1 * (Gp s : ℝ) * s.delta1) ((hG s + 3) * Real.logb 2 s.x)⌉₊ with hN
  have hN1 : N1 s - 1 = N := by
    unfold N1 orbitWindowCount
    rw [Nat.add_sub_cancel]
    rfl
  rw [hN1]
  have hmax : max (6 * Real.exp 1 * (Gp s : ℝ) * s.delta1) ((hG s + 3) * Real.logb 2 s.x) ≤ (N : ℝ) := Nat.le_ceil _
  have ha : 6 * Real.exp 1 * (Gp s : ℝ) * s.delta1 ≤ (N : ℝ) := le_trans (le_max_left _ _) hmax
  have hb : (hG s + 3) * Real.logb 2 s.x ≤ (N : ℝ) := le_trans (le_max_right _ _) hmax
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) ha
  have hNpos : 0 < N := by exact_mod_cast hNr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc binUpper (Gp s) s.delta1 N ≤ (Real.exp 1 * (Gp s : ℝ) * s.delta1 / N) ^ N :=
        binomial_tail_le_exp_bound (Gp s) N hNpos hδ0.le hδ1
    _ ≤ (Real.exp (-Real.log 2)) ^ N := by
        apply pow_le_pow_left₀ (by positivity)
        rw [Real.exp_neg, Real.exp_log (by norm_num), div_le_iff₀ hNr]
        linarith
    _ = Real.exp ((N : ℝ) * (-Real.log 2)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
        rw [scale_rpow_eq_exp]
        apply Real.exp_le_exp.2
        have e : (hG s + 3) * Real.logb 2 s.x * Real.log 2 = (hG s + 3) * Real.log s.x := by
          unfold Real.logb
          field_simp
        have := mul_le_mul_of_nonneg_right hb hlog2.le
        rw [e] at this
        linarith
end Formalism.MainNotions.G.TopChoiceBounds
