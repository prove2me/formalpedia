-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.window_length_le_ceil_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:58:58.640882+00:00
-- url     : https://prove2.me/submissions/a4795aa6-e074-4737-8327-74eb15ce4031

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
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hI : CornerGLContinuity.EstimatedPrimesExceedScale D L) (hK : SizeK L) :
    L2 D L.sc ≤ 2 * ⌈620 / L.sc.ez⌉₊ := by
  obtain ⟨hK1, hK2⟩ := hK
  set x := L.sc.x with hxdef
  set ε := L.sc.eps with hεdef
  have hx1 : 1 < x := L.sc.one_lt_alt
  have hx0 : 0 < x := lt_trans one_pos hx1
  have hε : 0 < ε := L.sc.eps_pos
  have hε2 : ε < 1 / 52 := L.sc.eps_lt
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hθ : szTh L = ε / 100 := rfl
  rw [hθ] at hK1 hK2
  have hk0 : (0 : ℝ) < D.R.k := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hK1
  have hlogk : Real.log D.R.k ≤ (9 / 2 + 10 * ε + ε / 100) * Real.log x := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log hk0 hK2
  have hxA : 0 < x ^ Scale.A := Real.rpow_pos_of_pos hx0 _
  have hZ : Real.log (((D.R.k : ℝ) * x ^ Scale.A) ^ 4) ≤ 124 * Real.log x := by
    rw [Real.log_pow, Real.log_mul hk0.ne' hxA.ne', Real.log_rpow hx0]
    have hA : Scale.A = 26 := rfl
    rw [hA]
    have : (9 / 2 + 10 * ε + ε / 100) * Real.log x ≤ 5 * Real.log x := by
      apply mul_le_mul_of_nonneg_right _ hlx.le
      linarith
    push_cast
    linarith
  unfold L2
  apply Nat.mul_le_mul_left
  apply csSup_le'
  rintro l ⟨q, hq, hc, rfl⟩
  unfold L1
  apply Nat.ceil_mono
  have hq1 := hI q hq hc
  have hez := L.sc.ez_pos
  have hlq : L.sc.ez / 5 * Real.log x < Real.log q := by
    rw [← Real.log_rpow hx0]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hx0 _) hq1
  have hlq0 : 0 < L.sc.ez / 5 * Real.log x := by positivity
  unfold Real.logb
  calc Real.log (((D.R.k : ℝ) * x ^ Scale.A) ^ 4) / Real.log q
      ≤ 124 * Real.log x / Real.log q := by
        apply div_le_div_of_nonneg_right hZ (le_of_lt (lt_trans hlq0 hlq))
    _ ≤ 124 * Real.log x / (L.sc.ez / 5 * Real.log x) := by
        apply div_le_div_of_nonneg_left (by positivity) hlq0 hlq.le
    _ = 620 / L.sc.ez := by field_simp; ring
end Formalism.MainNotions.G.TopChoiceBounds
