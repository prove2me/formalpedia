-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:24:18.616486+00:00
-- url     : https://prove2.me/submissions/cf1e0d01-3d8d-4c4b-a8a1-adccbaf9adb6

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
import Theorems.hex_65.hex_0d.Thm_Formalism_MainNotions_G_TopChoiceBounds_vertex_count_eq_card_tops
import Theorems.hex_22.hex_88.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_tI
import Theorems.hex_3f.hex_58.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_NE
import Theorems.hex_7e.hex_b6.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_real_br
import Theorems.hex_8c.hex_dc.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_fin
import Theorems.hex_72.hex_61.Thm_Formalism_MainNotions_G_TopChoiceBounds_density_sum_le_two_div
import Theorems.hex_05.hex_bb.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_a
import Theorems.hex_61.hex_3b.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_pow_add_pow_le_pow_eight
import Theorems.hex_3e.hex_e5.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_DIS
import Theorems.hex_d9.hex_ea.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_k
import Theorems.hex_e7.hex_4c.Thm_Formalism_MainNotions_G_TopChoiceBounds_initial_constant_bounds
import Theorems.hex_f0.hex_13.Thm_Formalism_MainNotions_G_TopChoiceBounds_vertex_density_lower_bound
import Theorems.hex_ff.hex_c5.Thm_Formalism_MainNotions_G_TopChoiceBounds_bt_NB
import Theorems.hex_96.hex_42.Thm_Formalism_MainNotions_G_TopChoiceBounds_rpow_half_sq_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce S Ce9 : ℝ) (H : bt_H D L K Ce S) (h90 : 0 ≤ Ce9) (p : ℕ)
    (t0 : HH D) (O : bt_O L X S p t0) (hpp : L.sc.p0 D.R.k ≤ (p : ℝ)) :
    ((⌈tIf K L p (addOrderOf (hP D p)) (topsPos D p t0) (wPos D p t0 (aL L)) (wPos D p t0 (bL L))⌉₊ : ℕ) : ℝ) ≤
        bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) ∧
      (DIf K L p (addOrderOf (hP D p)) : ℝ) ≤ bt_C K (rG L.sc) Ce9 * ((Nv X p t0 : ℝ) * (L.sc.a / p)) := by
  classical
  obtain ⟨hLa0, _, _, htII, hDII, _, _, hDI, htI1, htI2, _, _, _, _, _⟩ := hK
  have hS := H.forty_le_bound
  have hS0 : (0 : ℝ) ≤ S := by linarith only [hS]
  have ha1 := bt_a L.sc
  have ha0 : 0 < L.sc.a := by linarith only [ha1]
  have hr0 : (0 : ℝ) ≤ (rG L.sc : ℝ) := Nat.cast_nonneg _
  have hk5 := bt_k D
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith only [hk5]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast O.hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith only [hp2]
  have hN0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := by linarith only [O.N1]
  obtain ⟨hc0n, hc00, hcG0⟩ := initial_constant_bounds K Ce S H
  have A5 := vertex_density_lower_bound X K Ce S H p t0 O
  have hNB := bt_NB X S hS p t0 O
  have hQ0 : 0 ≤ Qp L.sc p := by unfold Qp; positivity
  have hN1S : (N1 L.sc : ℝ) ≤ S := le_trans H.N1 H.cl
  have hNp0 : 0 ≤ NplusF L.sc (addOrderOf (hP D p)) := by
    unfold NplusF
    have := J.delta1_pos L.sc
    positivity
  have hrC : 0 ≤ K.tII * (rG L.sc : ℝ) := mul_nonneg htII hr0
  have hB0 : 0 ≤ L.sc.a / p := by positivity
  have hE0 : 0 ≤ (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) := by positivity
  have hE : (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) ≤ S ^ 8 :=
    mul_pow_add_pow_le_pow_eight hS (by positivity) (by rw [rpow_half_sq_eq]; exact H.xA) (by positivity) hN1S hk0.le H.k
  have hDeq : DIf K L p (addOrderOf (hP D p)) = ⌈K.DI * NplusF L.sc (addOrderOf (hP D p)) *
      ((L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3)) * Real.logb p L.sc.a⌉₊ := by
    unfold DIf
    congr 1
    ring
  have hDS : (DIf K L p (addOrderOf (hP D p)) : ℝ) ≤ S ^ 13 := by
    rw [hDeq]
    exact bt_DIS hS hDI H.KDI hNp0 O.NpS hE0 hE O.lb0 O.lb
  constructor
  · refine bt_fin (c1 := 4 + 2 * K.kappaThresholdOne + K.kappaThresholdTwo) (by linarith only [htI1, htI2])
      (by unfold bt_C; linarith only [hr0, hrC, hDII, hDI, h90]) hNB ?_
    unfold tIf c6f
    rw [← vertex_count_eq_card_tops X O.hcl O.hrep]
    refine bt_real_tI htI1 htI2 hN0 ?_ (density_sum_le_two_div ha0 hp0 hk0 (le_trans H.firstLength_le_prime_bound hpp) H.La) ?_ A5
    · refine le_trans (Finset.sum_le_card_nsmul _ _ (2 * (L.sc.a / p)) ?_) ?_
      · intro y hy
        have hyT : y ∈ topsPos D p t0 := (Finset.mem_filter.1 hy).1
        have hyTT : t0 + (y : ℕ) • hP D p ∈ D.host.TT := (Finset.mem_filter.1 hyT).2
        split_ifs
        · linarith only [hB0]
        · refine le_trans (min_le_left _ _) ?_
          have e : wPos D p t0 (bL L) y = L.bT ⟨_, hyTT⟩ := by
            unfold wPos bL
            rw [dif_pos hyTT]
          rw [e]
          have := H.bot ⟨_, hyTT⟩
          linarith only [this, O.bB]
      · rw [nsmul_eq_mul]
        have hc : (((topsPos D p t0).filter (fun y => ¬ IsTypeV y)).card : ℝ) ≤ (Nv X p t0 : ℝ) := by
          rw [vertex_count_eq_card_tops X O.hcl O.hrep]
          exact_mod_cast Finset.card_filter_le _ _
        have := mul_le_mul_of_nonneg_right hc (by linarith only [hB0] : 0 ≤ 2 * (L.sc.a / p))
        linarith only [this]
    · exact bt_real_br hS hQ0 O.Q (by positivity) hDS htI2 H.integral_constant_le_bound hNp0
        (le_trans O.NpS (by nlinarith only [hS])) hk0.le H.k O.lb0 O.lb hcG0 H.c
        (by positivity) O.nS O.SB
  · rw [hDeq]
    refine bt_fin (c1 := K.DI) hDI (by unfold bt_C; linarith only [hr0, hrC, hDII, htI1, htI2, h90]) hNB ?_
    have := bt_real_NE hS hN0 O.Np hNp0 hE0 hE O.lb0 O.lb O.SB
    have h2 := mul_le_mul_of_nonneg_left this hDI
    linarith only [h2]
end Formalism.MainNotions.G.TopChoiceBounds
