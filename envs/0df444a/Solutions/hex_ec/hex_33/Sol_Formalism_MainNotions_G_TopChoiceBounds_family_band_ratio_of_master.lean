-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_band_ratio_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:18.538051+00:00
-- url     : https://prove2.me/submissions/c72fd7d7-c942-4732-a014-3ef72a5c4946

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
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_57.hex_e1.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_log_le_rpow_eventually_alt
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_b2.hex_3e.Thm_Formalism_MainNotions_G_TopChoiceBounds_band_ratio_le_rpow_neg_two
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hL : CornerGLContinuity.FamilyOrbitPositionsAndSizeBounds Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, rho (Fm.D x i) Fm.GK (Fm.L x i).sc ≤ x ^ (-2 : ℝ) := by
  have he := family_eps_pos Fm
  obtain ⟨i0⟩ := Fm.Ix_zero
  obtain ⟨Ce, hCe, hC⟩ := (hL 0 i0).2.1 (⌈8 * ((2 + 8 * eps) + 2) / eps⌉₊ + 1) (2 + 8 * eps) (by omega) (by positivity)
  have ev := ((((mul_log_le_rpow_eventually_alt Ce (eps / 100) (by positivity)).and (mul_log_le_rpow_eventually_alt 1 eps he)).and
    (const_le_rpow_eventually (2 * (8 + Fm.GK.rho) * Fm.GK.La) (1 / 2) (by norm_num))).and (Filter.eventually_ge_atTop 3)).and
    (Filter.eventually_gt_atTop Fm.x1)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hx0 x hx
  have hLx := Fm.L_x x i a5
  have hLe := Fm.L_eps x i
  have hsz := Fm.sizes x a5 i
  have hde0 : 0 < x ^ (-(eps / 8)) := Real.rpow_pos_of_pos (by linarith) _
  have hde1 : x ^ (-(eps / 8)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  obtain ⟨_, hN1, _, _⟩ := hC _ x hde0 hde1 a4
  have := band_ratio_le_rpow_neg_two (Fm.L x i) Fm.GK Fm.GK_nonneg hsz.1 hsz.2.2.1 ?_ ?_ ?_
  · rwa [hLx] at this
  · unfold N1 rG KG Formalism.MainNotions.G.hG Scale.delta1
    rw [hLx, hLe]
    exact le_trans hN1 a1
  · rw [hLx, hLe]; linarith
  · rw [hLx]; exact a3
end Formalism.MainNotions.G.TopChoiceBounds
