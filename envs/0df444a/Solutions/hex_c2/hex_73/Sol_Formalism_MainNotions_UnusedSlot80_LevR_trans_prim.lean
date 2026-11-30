-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.trans_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:48:49.905666+00:00
-- url     : https://prove2.me/submissions/0236a01b-26be-4518-b503-54c6c1224a68

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_ec.hex_86.Thm_Formalism_MainNotions_UnusedSlot80_LevR_root_eq_one
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_two_le
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
    (hcard : W.DelF.card = l - 1) (hζ₁ : IsPrimitiveRoot (P.ζQ 1) l)
    (ζ' : Om l) (hζ' : IsPrimitiveRoot ζ' l) :
    ∃ g : ↥(GK K), (g : GQ l) (P.ζQ 1) = ζ' := by
  classical
  have hl2 := (Fact.out : l.Prime).two_le

  obtain ⟨H, hH⟩ : ∃ H : Subgroup W.Gam, (H : Set W.Gam) = ↑W.DelF := ⟨
    { carrier := ↑W.DelF
      mul_mem' := by
        intro a b ha hb
        simp only [Finset.mem_coe, W.DelF_def] at ha hb ⊢
        obtain ⟨k, hk, hak⟩ := ha
        obtain ⟨k', hk', hbk⟩ := hb
        exact ⟨k * k', Nat.mul_pos hk hk', by
          rw [mul_pow, pow_mul, hak, one_pow, one_mul, mul_comm, pow_mul, hbk, one_pow]⟩
      one_mem' := by
        simp only [Finset.mem_coe, W.DelF_def]
        exact ⟨1, one_pos, one_pow _⟩
      inv_mem' := by
        intro a ha
        simp only [Finset.mem_coe, W.DelF_def] at ha ⊢
        obtain ⟨k, hk, hak⟩ := ha
        exact ⟨k, hk, by rw [inv_pow, hak, inv_one]⟩ }, rfl⟩
  have memH : ∀ x, x ∈ H ↔ x ∈ W.DelF := fun x => by
    rw [← SetLike.mem_coe, hH, Finset.mem_coe]
  have hHcard : Nat.card H = l - 1 := by
    rw [← hcard, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight memH)
  have hexp : ∀ δ ∈ W.DelF, δ ^ (l - 1) = 1 := by
    intro δ hδ
    have h : (⟨δ, (memH δ).mpr hδ⟩ : H) ^ (l - 1) = 1 := by
      rw [← hHcard]
      exact pow_card_eq_one'
    have h2 := congrArg (fun y : H => (y : W.Gam)) h
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using h2
  have hζpow : P.ζQ 1 ^ (l ^ 1) = 1 := by rw [pow_one]; exact hζ₁.pow_eq_one

  have key : ∀ g : ↥(GK K), (g : GQ l) (P.ζQ 1) = P.ζQ 1 → W.resΓ g ∈ W.DelF → W.resΓ g = 1 := by
    intro g hg hΔ
    obtain ⟨a, ha, hga⟩ := P.χQ_cyc (g : GQ l) 1 (P.ζQ 1) (by rw [pow_one]; exact hζ₁.pow_eq_one)
    rw [hg] at hga
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hga
      exact P.ζQ_one hga
    have hdvd : (l : ℤ) ∣ (a : ℤ) - 1 := by
      have e : P.ζQ 1 ^ (a - 1) = 1 := by
        have h0 : P.ζQ 1 ≠ 0 := hζ₁.ne_zero (by omega)
        apply mul_right_cancel₀ h0
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha0), ← hga, one_mul]
      have := (hζ₁.pow_eq_one_iff_dvd (a - 1)).mp e
      have h' : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ha0)]; simp
      rw [← h']
      exact_mod_cast this
    have hna : ‖((a : ℚ_[l]) - 1)‖ ≤ (l : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
      have := (Padic.norm_int_le_pow_iff_dvd ((a : ℤ) - 1) 1).mpr (by simpa using hdvd)
      simpa using this
    have ht1 : ‖(P.χQ (g : GQ l) : ℚ_[l]) - 1‖ < 1 := by
      have e : (P.χQ (g : GQ l) : ℚ_[l]) - 1 = ((P.χQ (g : GQ l) : ℚ_[l]) - a) + ((a : ℚ_[l]) - 1) := by
        ring
      rw [e]
      refine lt_of_le_of_lt ((Padic.nonarchimedean _ _).trans (max_le ha hna)) ?_
      have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
      rw [zpow_neg, zpow_natCast, pow_one]
      exact inv_lt_one_of_one_lt₀ hl1

    have hres := W.χΓ_res g
    have hPD := P.PD_χ K g
    have htl : (P.χQ (g : GQ l) : ℚ_[l]) ^ (l - 1) = 1 := by
      have e1 : (W.χΓ (W.resΓ g)) ^ (l - 1) = 1 := by rw [← map_pow, hexp _ hΔ, map_one]
      have e2 : algebraMap ↥(OL LL) ↥LL.1 ((W.χΓ (W.resΓ g) : ↥(OL LL))) ^ (l - 1) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, e1, Units.val_one, map_one]
      rw [hres, ← map_pow] at e2
      have e3 : ((((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l])) ^ (l - 1) = 1 :=
        (algebraMap ℚ_[l] ↥LL.1).injective (by rw [e2, map_one])
      rwa [hPD] at e3
    have ht := root_eq_one _ htl ht1
    have e4 : algebraMap ↥(OL LL) ↥LL.1 ((W.χΓ (W.resΓ g) : ↥(OL LL))) = 1 := by
      rw [hres, hPD, ht, map_one]
    have e5 : (W.χΓ (W.resΓ g) : ↥(OL LL)) = 1 :=
      Subtype.val_injective (by simpa using e4)
    exact W.χΓ_inj (by rw [map_one]; exact Units.ext e5)

  have hlift : ∀ δ : ↥W.DelF, ∃ g : ↥(GK K), W.resΓ g = δ := fun δ => W.resΓ_onto δ
  choose gδ hgδ using hlift
  have hcyc : ∀ δ : ↥W.DelF, ∃ a : ℕ, ((gδ δ : ↥(GK K)) : GQ l) (P.ζQ 1) = P.ζQ 1 ^ a := fun δ => by
    obtain ⟨a, -, h⟩ := P.χQ_cyc ((gδ δ : ↥(GK K)) : GQ l) 1 (P.ζQ 1) (by rw [pow_one]; exact hζ₁.pow_eq_one)
    exact ⟨a, h⟩
  choose aδ haδ using hcyc
  have hne : ∀ δ, ((aδ δ : ℕ) : ZMod l) ≠ 0 := by
    intro δ h
    rw [ZMod.natCast_eq_zero_iff] at h
    have h1 : P.ζQ 1 ^ aδ δ = 1 := (hζ₁.pow_eq_one_iff_dvd _).mpr h
    rw [← haδ δ] at h1
    have h2 : ((gδ δ : ↥(GK K)) : GQ l) (P.ζQ 1) = ((gδ δ : ↥(GK K)) : GQ l) 1 := by rw [h1, map_one]
    exact P.ζQ_one (((gδ δ : ↥(GK K)) : GQ l).injective h2)
  let U : ↥W.DelF → (ZMod l)ˣ := fun δ => Units.mk0 _ (hne δ)
  have hpowmod : ∀ n : ℕ, P.ζQ 1 ^ n = P.ζQ 1 ^ (n % l) := fun n => by
    conv_lhs => rw [← Nat.mod_add_div n l, pow_add, pow_mul, hζ₁.pow_eq_one, one_pow, mul_one]
  have hUinj : Function.Injective U := by
    intro δ δ' h
    have h1 : ((aδ δ : ℕ) : ZMod l) = ((aδ δ' : ℕ) : ZMod l) := congrArg Units.val h
    rw [ZMod.natCast_eq_natCast_iff] at h1
    have h2 : ((gδ δ : ↥(GK K)) : GQ l) (P.ζQ 1) = ((gδ δ' : ↥(GK K)) : GQ l) (P.ζQ 1) := by
      rw [haδ, haδ, hpowmod (aδ δ), hpowmod (aδ δ'), h1]
    set g := (gδ δ')⁻¹ * gδ δ
    have hg : (g : GQ l) (P.ζQ 1) = P.ζQ 1 := by
      simp only [g, Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, h2]
      exact AlgEquiv.symm_apply_apply _ _
    have hgΔ : W.resΓ g = (δ' : W.Gam)⁻¹ * δ := by simp [g, hgδ]
    have hmem : W.resΓ g ∈ W.DelF := by
      rw [hgΔ]
      exact (memH _).mp (H.mul_mem (H.inv_mem ((memH _).mpr δ'.2)) ((memH _).mpr δ.2))
    have := key g hg hmem
    rw [hgΔ, inv_mul_eq_one] at this
    exact Subtype.ext this.symm
  have hUbij : Function.Bijective U := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hUinj, by rw [Fintype.card_coe, hcard, ZMod.card_units]⟩
  obtain ⟨i, hi, hζi⟩ := hζ₁.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have hi0 : ((i : ℕ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have : i = 0 := Nat.eq_zero_of_dvd_of_lt hd hi
    subst this
    rw [pow_zero] at hζi
    exact hζ'.ne_one (Fact.out : l.Prime).one_lt hζi.symm
  obtain ⟨δ, hδ⟩ := hUbij.2 (Units.mk0 _ hi0)
  have h1 : ((aδ δ : ℕ) : ZMod l) = ((i : ℕ) : ZMod l) := congrArg Units.val hδ
  rw [ZMod.natCast_eq_natCast_iff] at h1
  refine ⟨gδ δ, ?_⟩
  rw [haδ, hpowmod, h1, ← hpowmod, hζi]
end Formalism.MainNotions.UnusedSlot80.LevR
