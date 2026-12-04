-- Prove2me | solution 1 for GlobalTheory.EX.WinLow.places_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:36.299212+00:00
-- url     : https://prove2.me/submissions/93d61578-0981-4644-a72f-1d439abebfc5

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_c6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostBoundsTwoMulRpowLogSqLe
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodTopCountLeConstMulLog
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_5f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DimVRowPos
import Definitions.hex_f7.hex_46.Def_Development_AutomorphicArithmetic_WeightCongruences_TorsionOrderLeTwoMulFinrankSq
import Definitions.hex_87.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowLower
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
import Theorems.hex_d3.hex_4d.Thm_GlobalTheory_EX_WinLow_bottom_len
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_EX_WinLow_finrank_E
import Theorems.hex_30.hex_f6.Thm_GlobalTheory_EX_WinLow_place_data
import Theorems.hex_c6.hex_16.Thm_GlobalTheory_EX_WinLow_scale_sizes
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_fa.hex_82.Thm_UpperTheory_torsionOrder_le_two_mul_finrank_sq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
namespace GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
private theorem roots_le {R : Ranks} (H : Host R) : NumberField.Units.torsionOrder H.E ≤ 8 * R.f ^ 2 := by
  have h := UpperTheory.torsionOrder_le_two_mul_finrank_sq H.E
  rw [finrank_E H] at h
  linarith
private theorem span_roots (eps cD ch : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hcD : 0 ≤ cD) (hch : 0 ≤ ch) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R →
      R.m * (h0v s ch : ℝ) + 8 * (R.f : ℝ) ^ 2 + 2 ≤ s.b := by
  obtain ⟨x1, hx1⟩ := rank_basic_bounds eps h0 h1
  obtain ⟨x2, hx2⟩ := scale_sizes eps cD (ch + 7) h0 h1 hcD (by linarith)
  refine ⟨max 8 (max x1 x2), fun s R he hx hR => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨h8, hxa, hxb⟩ := hx
  obtain ⟨hf, -⟩ := hx1 s R he hxa hR
  obtain ⟨-, -, -, -, s5, -⟩ := hx2 s R he hxb hR
  have hxp : 0 < s.x := by linarith
  have hf' : (R.f : ℝ) ≤ s.x ^ (3 : ℕ) := by exact_mod_cast hf
  have o3 : 1 ≤ s.x ^ ch := Real.one_le_rpow (by linarith) hch
  have hH : (h0v s ch : ℝ) ≤ 4 * s.x ^ ch := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ s.x ^ ch by positivity)).le
    unfold h0v; push_cast; linarith
  have hH' : 2 * (s.x ^ ch * s.x ^ (7 : ℕ)) ≤ (h0v s (ch + 7) : ℝ) := by
    have := Nat.le_ceil (s.x ^ (ch + 7))
    have e : s.x ^ (ch + 7) = s.x ^ ch * s.x ^ (7 : ℕ) := by
      rw [Real.rpow_add hxp]; norm_cast
    unfold h0v; push_cast; linarith
  have hm : (1 : ℝ) ≤ R.m := by exact_mod_cast (by have := R.two_le_m; omega : 1 ≤ R.m)
  have hf2 : (R.f : ℝ) ^ 2 ≤ s.x ^ (6 : ℕ) := by
    calc (R.f : ℝ) ^ 2 ≤ (s.x ^ (3 : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) hf' 2
      _ = _ := by ring
  have p6 : 1 ≤ s.x ^ (6 : ℕ) := one_le_pow₀ (by linarith)
  have p7 : 8 * s.x ^ (6 : ℕ) ≤ s.x ^ (7 : ℕ) := by
    rw [pow_succ' s.x 6]; exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hz : 1 ≤ (R.m : ℝ) * s.x ^ ch := one_le_mul_of_one_le_of_one_le hm o3
  have a1 := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ R.m)
  have a2 := mul_le_mul_of_nonneg_left hH' (by linarith : (0 : ℝ) ≤ R.m)
  have a3 : (R.m : ℝ) * s.x ^ ch * 4 ≤ (R.m : ℝ) * s.x ^ ch * s.x ^ (7 : ℕ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have a4 : s.x ^ (7 : ℕ) ≤ (R.m : ℝ) * s.x ^ ch * s.x ^ (7 : ℕ) := le_mul_of_one_le_left (by linarith) hz
  linarith
end GlobalTheory.EX.WinLow
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem NumberField
noncomputable section
open GlobalTheory GlobalTheory.EX GlobalTheory.EX.WinLow
open Formalism.MainNotions.StandardLattice Finset
namespace GlobalTheory.EX.WinLow
theorem _root_.solution (eps : ℝ) (C : FC) (cD ch : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hC : Std C) (hcD : 0 ≤ cD)
    (hch : 0 ≤ ch) : ∃ x0 : ℝ, ∀ (s : Scale) (P : PreCh) (q1 : ℕ) (a b : P.R.A → ℤ)
      (c : P.Word → Fin (P.R.k - 2) → Bool), s.eps = eps → x0 ≤ s.x → ChOK s C cD ch P q1 a b c →
      ∀ u τ, Formalism.LogVandermondeBounds.StandardLattice.PlaceData s.x (Delv s cD) s.a s.b P.R.k P.R.m (seqOf (P.hcW u τ).u) (seqOf (P.hcW u τ).v)
        (seqOf (P.hcW u τ).b) (seqOf (P.hcW u τ).e) ∧ ∀ j < P.R.m, 1 ≤ seqOf (P.hcW u τ).e j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hmid, -⟩ := hC
  have hLa : 1 ≤ C.GK.La := hmid _ (by simp [FC.cMid])
  obtain ⟨x1, hx1⟩ := bottom_len eps C.GK h0 h1 hLa
  obtain ⟨x2, hx2⟩ := scale_sizes eps cD ch h0 h1 hcD hch
  obtain ⟨x3, hx3⟩ := span_roots eps cD ch h0 h1 hcD hch
  refine ⟨max (max x1 x2) x3, fun s P q1 a b c he hx h u τ => ?_⟩
  simp only [max_le_iff] at hx
  have hbl := hx1 s P.R he hx.1.1 h.rank
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -⟩ := hx2 s P.R he hx.1.2 h.rank
  have s8 := hx3 s P.R he hx.2 h.rank
  have hf0 : (0 : ℝ) ≤ (P.R.f : ℝ) ^ 2 := by positivity
  obtain ⟨v1, v2, ⟨b1, v3, v4, v5, v6⟩, -⟩ := h.hc u
  have hx1' := s.one_lt_alt
  have hxp : 0 < s.x := by linarith
  have hk := P.R.m_add_three_le_k
  have hk2 : (2 : ℝ) ≤ P.R.k := by exact_mod_cast (by omega : 2 ≤ P.R.k)
  have hD : (1 : ℝ) ≤ (Delv s cD : ℝ) := by
    have : 0 < ⌈s.x ^ cD⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hxp _)
    exact_mod_cast this
  have htop : (τ : P.R.GG) ∈ P.H.topPlaces → ∃ t : P.H.TT, (τ : P.R.GG) = P.R.tau1 t := by
    intro h1
    unfold Host.topPlaces at h1
    obtain ⟨t, ht, e⟩ := Finset.mem_image.1 h1
    exact ⟨⟨t, ht⟩, e.symm⟩
  have hb1 : s.w'' P.R.n ≤ (b1 τ : ℝ) ∧ (b1 τ : ℝ) ≤ s.b + 8 * (P.R.f : ℝ) ^ 2 + 2 := by
    by_cases c1 : (τ : P.R.GG) ∈ P.H.topPlaces
    · obtain ⟨t, ht⟩ := htop c1
      obtain ⟨-, w1, w2⟩ := h.win t t.2
      have f1 : (0 : ℝ) ≤ (⌊s.b' / s.x⌋ : ℤ) := by exact_mod_cast Int.floor_nonneg.2 (by positivity)
      have f2 : ((⌊s.b' / s.x⌋ : ℤ) : ℝ) ≤ s.b' := (Int.floor_le _).trans (div_le_self s3 hx1'.le)
      rw [v4 τ t ht]
      push_cast
      constructor <;> linarith
    · by_cases c2 : (τ : P.R.GG) ∈ P.H.thickPlaces
      · have f1 := Int.le_ceil s.b
        have f2 := Int.ceil_lt_add_one s.b
        obtain ⟨e1, e2⟩ := v5 τ c2
        have e3 : ((⌈s.b⌉ : ℤ) : ℝ) ≤ (b1 τ : ℝ) := by exact_mod_cast e1
        have e4 : (b1 τ : ℝ) < ((⌈s.b⌉ : ℤ) : ℝ) + (NumberField.Units.torsionOrder P.H.E : ℝ) := by exact_mod_cast e2
        have e5 : (NumberField.Units.torsionOrder P.H.E : ℝ) ≤ 8 * (P.R.f : ℝ) ^ 2 := by exact_mod_cast roots_le P.H
        constructor <;> linarith
      · have f1 := Int.le_ceil (s.w'' P.R.n)
        have f2 := Int.ceil_lt_add_one (s.w'' P.R.n)
        rw [v6 τ ⟨τ.2, c1, c2⟩]
        constructor <;> linarith
  refine place_data (P.hcW u τ) s.x (Delv s cD) s.a s.b (h0v s ch) (b1 τ) hx1'.le hD (by positivity)
    (fun i => ?_) (fun hp hp' => ?_) (fun j => ?_) (s1.trans hb1.1) (by linarith [hb1.2])
  · rw [v1 τ i]; push_cast; rfl
  · by_cases c1 : (τ : P.R.GG) ∈ P.H.topPlaces
    · left
      obtain ⟨t, ht⟩ := htop c1
      obtain ⟨⟨-, w0⟩, w1, w2⟩ := h.win t t.2
      obtain ⟨e1, e2⟩ := h.top u τ t hp ht
      have ha : 0 ≤ s.a := by linarith
      have o1 : 1 ≤ s.x ^ (Scale.A / 2) := Real.one_le_rpow hx1'.le (by norm_num [Scale.A])
      have o2 : s.a / ((P.R.k : ℝ) * s.x ^ (Scale.A / 2)) ≤ s.a / 2 :=
        div_le_div_of_nonneg_left ha (by norm_num) (by nlinarith)
      rw [e1, e2]
      push_cast
      constructor <;> linarith
    · right
      obtain ⟨e1, e2⟩ := v2 τ hp c1
      rw [e1, e2]
      push_cast
      exact ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := v3 τ j
    refine ⟨?_, ?_⟩
    · rw [e1]; push_cast; rfl
    · rw [e2]; push_cast; rfl
end GlobalTheory.EX.WinLow
