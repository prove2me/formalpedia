-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_proof_d32982fffe6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:01.612623+00:00
-- url     : https://prove2.me/submissions/d768a920-d5c9-4fe5-8650-bdc77061f41c

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_64.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538
import Theorems.hex_5d.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_le_of_injOn_6ef51f01e017
import Theorems.hex_9a.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb
import Theorems.hex_ee.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_hermZpow_35eeeeefb32f
import Theorems.hex_e5.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_nef_hermZpow_dd5d8ede15e2
import Theorems.hex_59.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_hermZpow_52144e6d5c2f
import Theorems.hex_f1.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_fam_hermZpow_d1dbedf9b022
import Theorems.hex_d4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_a_65b943440d1d
import Theorems.hex_59.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_constShift_h_602a22c4e417
import Theorems.hex_49.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_semipos_constShift_d656a3f6555d
import Theorems.hex_02.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
import Theorems.hex_7d.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallGen_constShift_912bf435ca75
import Theorems.hex_8e.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_le_nm_5811ed891d60
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open Mono
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace G3
theorem _root_.solution (hLR : LocalRep.Statement) (hCS : ConstantShift.Statement) (h6 : ArithmeticVolumeBig.Statement)
    (h7 : G7.Statement) (hPack : PackingStatement) : G3.Statement := by
  intro K _ ι _ Ω _ _ y D M L' P0 P0' II a iota hD hII har hb hM hL hLc ha hio hbd
  have hsmL : IsSmoothHerm L' := hL.semipos.1
  have hsmM : IsSmoothHerm M := hM.semipos.1
  have hfam : IsIntersectionFamily (II K ι) := hII K ι
  have hF : (0 : ℝ) < ((D + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hapos : (0 : ℝ) < (a : ℝ) ^ (D + 1) := pow_pos ha0 _
  have key : ∀ η : ℝ, 0 < η →
      II K ι (mCoordIdeal y) (D + 1) (fun _ => M) ≤
        II K ι (mCoordIdeal y) (D + 1) (fun _ => L') + ((D : ℝ) + 1) * η * geomDeg (mCoordIdeal y) L' D := by
    intro η hη
    have hLa : (HermLine.constShift L' (-η)).a = L'.a := constShift_a L' (-η)
    have hLh : ∀ z, (HermLine.constShift L' (-η)).h z = Real.exp η * L'.h z := fun z => by
      rw [constShift_h, neg_neg]
    have hLsm : IsSmoothHerm (HermLine.constShift L' (-η)) := (semipos_constShift hL.semipos (-η)).1
    obtain ⟨n₀, O, -, hOd, hOb⟩ := hbd η hη
    obtain ⟨hfin, C, hC⟩ := hPack K ι Ω y D (HermLine.constShift L' (-η))
      (chartLat y (HermLine.constShift L' (-η)).a) har hb hLsm
      (fun τ => chartLat_le_nm y (HermLine.constShift L' (-η)).a τ)
    have hG7 := h7 K ι Ω y D (HermLine.constShift L' (-η)) P0' II hD hII har hb
      (smallGen_constShift hL (by linarith)) (conj_constShift hLc (-η))
    have hG6 := h6 K ι Ω y D (Inter.hermZpow M a) P0 II hD hII har hb hM.normalForm_baseLattice_le_dualSpan_sup_line
      (semipos_hermZpow hM.semipos a) (nef_hermZpow hM.nef a) (conj_hermZpow hM.conjInv a)
    rw [fam_hermZpow hfam har hsmM a] at hG6
    have hCS' := hCS K ι (II K ι) (mCoordIdeal y) D L' (-η) hfam har hsmL

    set v : ℕ → ℝ := fun n => smallSectionCount (IsSmallH (mCoordIdeal y) y (HermLine.constShift L' (-η)))
      (chartLat y (HermLine.constShift L' (-η)).a) n / ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) with hv
    have hv_bdd : ∀ n, v n ≤ |C| * ((D + 1).factorial : ℝ) * 2 ^ (D + 1) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hv]
        simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
          zero_pow, zero_div, div_zero]
        positivity
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hnpos : (0 : ℝ) < (n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) := by positivity
        rw [hv]
        dsimp only
        rw [div_le_iff₀ hnpos]
        have h1 := (hC n).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        have h2 : ((n : ℝ) + 1) ^ (D + 1) ≤ (2 * n) ^ (D + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        calc _ ≤ |C| * ((n : ℝ) + 1) ^ (D + 1) := h1
          _ ≤ |C| * (2 * n) ^ (D + 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
          _ = |C| * ((D + 1).factorial : ℝ) * 2 ^ (D + 1) * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by
            rw [mul_pow]
            field_simp
    have hvB : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_of ⟨_, hv_bdd⟩
    have hlimL : limsup v atTop ≤ II K ι (mCoordIdeal y) (D + 1) (fun _ => HermLine.constShift L' (-η)) := hG7

    have hcmp : ∀ n, n₀ ≤ n → a ∣ n →
        smallSectionCount (IsSmallH (mCoordIdeal y) y M) (chartLat y M.a) n ≤
          smallSectionCount (IsSmallH (mCoordIdeal y) y (HermLine.constShift L' (-η)))
            (chartLat y (HermLine.constShift L' (-η)).a) n := by
      intro n hn hdvd
      obtain ⟨hinj, hmaps⟩ := hio n hdvd
      refine smallSectionCount_le_of_injOn (iota n) hinj (fun s hs hsm => ⟨?_, ?_⟩) (hfin n)
      · rw [hLa]
        exact hmaps hs
      · intro dg dh g h z hg hh hd he hz
        rw [hLa] at hd
        have hbd' := bound_of_ptBoundOn hLR hsmL hs (hmaps hs) hsm hOd (hOb n hn hdvd s hs)
          (Real.exp_pos _).le dg dh g h z hg hh hd he hz
        rw [hLh, mul_pow, ← Real.exp_nat_mul]
        calc _ ≤ _ := hbd'
          _ = _ := by ring

    have hchain : ∀ ε : ℝ, 0 < ε →
        (a : ℝ) ^ (D + 1) * II K ι (mCoordIdeal y) (D + 1) (fun _ => M) ≤
          (a : ℝ) ^ (D + 1) * (limsup v atTop + ε) := by
      intro ε hε
      refine hG6.trans ?_
      unfold arVolP
      have hev1 : ∀ᶠ n in atTop, v n < limsup v atTop + ε :=
        eventually_lt_of_limsup_lt (by linarith) hvB
      have hten : Tendsto (fun m : ℕ => a * m) atTop atTop :=
        tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m ha) tendsto_id
      have hev2 : ∀ᶠ m in atTop, v (a * m) < limsup v atTop + ε := hten.eventually hev1
      refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun m =>
        div_nonneg (Real.log_natCast_nonneg _) (by positivity)) ?_
      filter_upwards [hev2, eventually_ge_atTop (max n₀ 1)] with m hm hm1
      have hm1' : 1 ≤ m := le_of_max_le_right hm1
      have hmn : n₀ ≤ a * m := (le_of_max_le_left hm1).trans (Nat.le_mul_of_pos_left m ha)
      rw [one_mul, smallSectionCount_tensorPower]
      have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1'
      have hmpos : (0 : ℝ) < (m : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ) := by positivity
      have hc := hcmp (a * m) hmn (dvd_mul_right a m)
      calc _ ≤ smallSectionCount (IsSmallH (mCoordIdeal y) y (HermLine.constShift L' (-η)))
            (chartLat y (HermLine.constShift L' (-η)).a) (a * m) / ((m : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) :=
            div_le_div_of_nonneg_right hc hmpos.le
        _ = (a : ℝ) ^ (D + 1) * v (a * m) := by
            rw [hv]
            dsimp only
            push_cast
            field_simp
            ring
        _ ≤ (a : ℝ) ^ (D + 1) * (limsup v atTop + ε) := mul_le_mul_of_nonneg_left hm.le hapos.le
    have hM_le : II K ι (mCoordIdeal y) (D + 1) (fun _ => M) ≤ limsup v atTop :=
      le_of_forall_pos_le_add fun ε hε => le_of_mul_le_mul_left (hchain ε hε) hapos
    calc _ ≤ limsup v atTop := hM_le
      _ ≤ _ := hlimL
      _ = _ := by
        rw [hCS']
        ring

  refine le_of_forall_pos_le_add fun ε hε => ?_
  set G := geomDeg (mCoordIdeal y) L' D
  have hη0 : 0 < ε / (((D : ℝ) + 1) * (|G| + 1)) := by positivity
  refine (key _ hη0).trans ?_
  have h1 : ((D : ℝ) + 1) * (ε / (((D : ℝ) + 1) * (|G| + 1))) * G ≤
      ((D : ℝ) + 1) * (ε / (((D : ℝ) + 1) * (|G| + 1))) * (|G| + 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self G).trans (by linarith)) (by positivity)
  have h2 : ((D : ℝ) + 1) * (ε / (((D : ℝ) + 1) * (|G| + 1))) * (|G| + 1) = ε := by
    field_simp
  linarith
end G3
end GroundTheory.Heights₂.Heights.HilbertSamuel
