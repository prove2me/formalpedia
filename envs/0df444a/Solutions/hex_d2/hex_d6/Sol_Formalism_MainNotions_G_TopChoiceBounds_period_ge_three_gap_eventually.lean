-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.period_ge_three_gap_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:27.234294+00:00
-- url     : https://prove2.me/submissions/8b8cbae7-b6ac-4db6-8d52-6adffe012478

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
import Theorems.hex_30.hex_5a.Thm_Formalism_MainNotions_G_TopChoiceBounds_logBoundConstant_pos
import Theorems.hex_07.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_size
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (eps : ℝ) (he : 0 < eps) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n' : ℕ, x ^ (eps / 4) ≤ n' →
    3 * goodG' (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (x ^ (-(eps / 8))) (2 + 8 * eps) x ≤ n' := by
  set r := ⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1 with hr
  set h := 2 + 8 * eps with hh
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hC := logBoundConstant_pos r h hh0
  set A := 48 * logBoundConstant r h / eps with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨max 3 (A ^ (16 / eps)), ?_⟩
  intro x hx n' hn
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxA : A ^ (16 / eps) ≤ x := le_trans (le_max_right _ _) hx
  have hde : 0 < x ^ (-(eps / 8)) := Real.rpow_pos_of_pos hx0 _
  have hde1 : x ^ (-(eps / 8)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  obtain ⟨a1, _, _⟩ := bc_size r (x ^ (-(eps / 8))) h x hh0 hde hde1 hx3
  have hy : A ≤ x ^ (eps / 16) := by
    have h1 : (A ^ (16 / eps)) ^ (eps / 16) ≤ x ^ (eps / 16) :=
      Real.rpow_le_rpow (by positivity) hxA (by positivity)
    rwa [← Real.rpow_mul hA0.le, show 16 / eps * (eps / 16) = 1 by field_simp, Real.rpow_one] at h1
  have hlog : Real.log x ≤ x ^ (eps / 16) / (eps / 16) := Real.log_le_rpow_div hx0.le (by positivity)
  set y := x ^ (eps / 16) with hyd
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have e8 : x ^ (eps / 8) = y * y := by
    rw [hyd, ← Real.rpow_add hx0]; congr 1; ring
  have e4 : x ^ (eps / 4) = (y * y) * (y * y) := by
    rw [← e8, ← Real.rpow_add hx0]; congr 1; ring
  have em : x ^ (-(eps / 8)) = (y * y)⁻¹ := by rw [Real.rpow_neg hx0.le, e8]
  rw [em] at a1
  have hyy : 0 < y * y := by positivity
  have a2 : (goodG' r ((y * y)⁻¹) h x : ℝ) ≤ logBoundConstant r h * Real.log x * (y * y) := by
    have := mul_le_mul_of_nonneg_right a1 hyy.le
    rwa [mul_assoc, inv_mul_cancel₀ hyy.ne', mul_one] at this
  have a3 : 3 * (logBoundConstant r h * Real.log x) ≤ y * y := by
    have h1 : 3 * (logBoundConstant r h * Real.log x) ≤ 3 * (logBoundConstant r h * (y / (eps / 16))) := by gcongr
    have h2 : 3 * (logBoundConstant r h * (y / (eps / 16))) = A * y := by rw [hA]; field_simp; ring
    have h3 : A * y ≤ y * y := by gcongr
    linarith
  have fin : (3 * goodG' r ((y * y)⁻¹) h x : ℝ) ≤ n' := by
    calc (3 * goodG' r ((y * y)⁻¹) h x : ℝ) ≤ 3 * (logBoundConstant r h * Real.log x * (y * y)) := by gcongr
      _ = (3 * (logBoundConstant r h * Real.log x)) * (y * y) := by ring
      _ ≤ (y * y) * (y * y) := by gcongr
      _ = x ^ (eps / 4) := e4.symm
      _ ≤ n' := hn
  rw [em]
  exact_mod_cast fin
end Formalism.MainNotions.G.TopChoiceBounds
