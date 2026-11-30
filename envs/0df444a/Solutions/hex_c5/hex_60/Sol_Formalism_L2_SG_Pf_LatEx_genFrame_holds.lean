-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatEx.genFrame_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:09:17.388225+00:00
-- url     : https://prove2.me/submissions/662aa269-8724-4937-a2d1-23e92f6cdadf

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_6d.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDefs
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsSat
import Definitions.hex_c3.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExistsDiff
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_8b.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TameSurjectivity_RecUnram
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fe.hex_20.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsVecOfHermRep
import Definitions.hex_24.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLand
import Definitions.hex_53.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LatExists
import Theorems.hex_12.hex_f0.Thm_Formalism_L2_SG_Pf_LatEx_hconj
import Theorems.hex_24.hex_4a.Thm_Formalism_L2_SG_Pf_LatEx_hsmulL
import Theorems.hex_50.hex_b6.Thm_Formalism_L2_SG_Pf_LatEx_mem_latSpan
import Theorems.hex_fe.hex_47.Thm_Formalism_L2_SG_Pf_LatEx_mem_of_dual
import Theorems.hex_73.hex_7e.Thm_Formalism_L2_SG_Pf_LatEx_fi_neg
import Theorems.hex_4e.hex_2f.Thm_Formalism_L2_SG_Pf_LatEx_fi_sum
import Theorems.hex_cc.hex_bb.Thm_Formalism_L2_SG_Pf_LatEx_fi_intm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_38.hex_68.Thm_Formalism_HermitianLattices_Ext_L3_StandardSymmetricSums_star_int
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8e.hex_f2.Thm_PI_SRW_dualFamilyExists
import Theorems.hex_cc.hex_e0.Thm_PI_SRW_fi_add
import Theorems.hex_4c.hex_ce.Thm_PI_SRW_fi_zero
import Theorems.hex_29.hex_8e.Thm_PI_SRW_osmul
import Theorems.hex_d9.hex_d7.Thm_PI_SRW_pair_int
import Theorems.hex_3c.hex_d9.Thm_PI_SRW_retraction_reduction
import Theorems.hex_3c.hex_e2.Thm_PI_SRW_sesquilinearRepresentation
import Theorems.hex_60.hex_b1.Thm_PI_SRW_star_int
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatEx
open Formalism.L2.SG.Saturated
namespace Formalism.L2.SG.Pf.LatEx
theorem _root_.solution : GenFrame := by
  intro E _ _ _ S Λ hlat hU htr n e c hind hiso hc0 hX
  obtain ⟨s0, hs0⟩ := htr
  obtain ⟨s1, hs1⟩ := PI.SRW.star_int s0
  let N : Submodule (𝓞 E) S.V := Λ ⊓ (Submodule.span E (Set.range e)).restrictScalars (𝓞 E)
  have hNΛ : N ≤ Λ := inf_le_left
  have hsat : ∀ (o : 𝓞 E) (x : S.V), o ≠ 0 → x ∈ Λ → o • x ∈ N → x ∈ N := by
    intro o x ho hx hox
    have h1 := (Submodule.mem_inf.1 hox).2
    rw [Submodule.restrictScalars_mem] at h1
    have hoE : (o : E) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff).2 ho
    rw [PI.SRW.osmul] at h1
    have h2 := (Submodule.span E (Set.range e)).smul_mem (o : E)⁻¹ h1
    rw [smul_smul, inv_mul_cancel₀ hoE, one_smul] at h2
    exact Submodule.mem_inf.2 ⟨hx, (Submodule.restrictScalars_mem _ _ _).2 h2⟩
  obtain ⟨ρ, hρN, hρid⟩ := PI.SRW.retraction_reduction E S.V Λ N hNΛ hlat.fg hsat
  obtain ⟨cf, hcf⟩ := PI.SRW.dualFamilyExists E S.V n e hind
  have hcfN : ∀ b, ∀ y ∈ N, cf b y ∈ c b := by
    intro b y hy
    have hy' : y ∈ latSpan c e := by rw [← hX]; exact hy
    obtain ⟨x, hx, rfl⟩ := (mem_latSpan c e y).1 hy'
    simp only [map_sum, map_smul, hcf, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact hx b
  have hw := fun b : Fin n =>
    PI.SRW.sesquilinearRepresentation E S.V S.hT S.nondeg Λ hlat (((cf b).restrictScalars (𝓞 E)).comp ρ)
  choose f0 hf0 using hw
  have hf0v : ∀ b, ∀ y (hy : y ∈ Λ), S.hT (f0 b) y = cf b (ρ ⟨y, hy⟩) := fun b y hy => hf0 b ⟨y, hy⟩
  have hf0Λ : ∀ b, ∀ y ∈ Λ, S.hT (f0 b) y ∈ c b := fun b y hy => by
    rw [hf0v b y hy]; exact hcfN b _ (hρN _)
  have hceN : ∀ a, ∀ x ∈ c a, x • e a ∈ N := fun a x hx => by
    have h1 : x • e a ∈ latSpan c e := Submodule.subset_span ⟨a, x, hx, rfl⟩
    rw [← hX] at h1; exact h1
  have hceΛ : ∀ a, ∀ x ∈ c a, x • e a ∈ Λ := fun a x hx => (hceN a x hx).1
  have hf0e : ∀ b a, S.hT (f0 b) (e a) = if b = a then 1 else 0 := by
    intro b a
    have hne : (c a : Submodule (𝓞 E) E) ≠ ⊥ := FractionalIdeal.coeToSubmodule_ne_bot.2 (hc0 a)
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxN := hceN a x hx
    have h1 := hf0v b (x • e a) hxN.1
    rw [hρid ⟨_, hxN.1⟩ hxN] at h1
    simp only [map_smul, hcf, smul_eq_mul] at h1
    exact mul_left_cancel₀ hx0 h1
  have hef0 : ∀ a b, S.hT (e a) (f0 b) = if a = b then 1 else 0 := by
    intro a b
    rw [← hconj, hf0e b a]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  have hstar : ∀ k, ∀ y ∈ Λ, S.hT (e k) y • f0 k ∈ Λ := by
    intro k y hy
    refine mem_of_dual hU (fun l hl => ?_)
    obtain ⟨o, ho⟩ := PI.SRW.pair_int S hU hy (hceΛ k _ (hf0Λ k l hl))
    refine ⟨o, ?_⟩
    rw [ho, hsmulL, map_smul, smul_eq_mul, ← hconj (f0 k) l]
    ring
  let cc : Fin n → Fin n → E := fun a b =>
    if a < b then -S.hT (f0 a) (f0 b) else if a = b then -(S.hT (f0 b) (f0 b) * (s0 : E)) else 0
  have hsum : ∀ a b, S.hT (f0 a) (f0 b) + cc a b + star (cc b a) = 0 := by
    intro a b
    rcases lt_trichotomy a b with hab | hab | hab
    · have h1 : ¬ b < a := not_lt.2 hab.le
      have h2 : b ≠ a := hab.ne'
      simp [cc, hab, h1, h2]
    · subst hab
      simp only [cc, lt_irrefl, ↓reduceIte]
      rw [star_neg, star_mul', hconj]
      have h3 : S.hT (f0 a) (f0 a) * (s0 : E) + S.hT (f0 a) (f0 a) * star (s0 : E) = S.hT (f0 a) (f0 a) := by
        rw [← mul_add, hs0, mul_one]
      linear_combination -h3
    · have h1 : ¬ a < b := not_lt.2 hab.le
      have h2 : a ≠ b := hab.ne'
      simp [cc, hab, h1, h2, hconj]
  have hterm : ∀ k b, ∀ y ∈ Λ, star (cc k b) * S.hT (e k) y ∈ c b := by
    intro k b y hy
    have hm := hf0Λ b _ (hstar k y hy)
    rw [map_smul, smul_eq_mul] at hm
    rcases lt_trichotomy k b with hkb | hkb | hkb
    · simp only [cc, hkb, ↓reduceIte, star_neg, hconj, neg_mul]
      exact fi_neg (by rw [mul_comm]; exact hm)
    · subst hkb
      have key : star (cc k k) * S.hT (e k) y = -((s1 : E) * (S.hT (e k) y * S.hT (f0 k) (f0 k))) := by
        simp only [cc, lt_irrefl, ↓reduceIte]
        rw [star_neg, star_mul', hconj, hs1]
        ring
      rw [key]
      exact fi_neg (fi_intm s1 hm)
    · have h1 : ¬ k < b := not_lt.2 hkb.le
      have h2 : k ≠ b := hkb.ne'
      simp only [cc, h1, h2, ↓reduceIte, star_zero, zero_mul]
      exact PI.SRW.fi_zero _
  refine ⟨fun b => f0 b + ∑ k, cc k b • e k, ?_, ?_, ?_⟩
  · intro a b
    have h := hsum a b
    simp [map_sum, hf0e, hef0, hiso, Finset.sum_ite_eq', starRingEnd_apply]
    linear_combination h
  · intro a b
    simp [map_sum, hiso, hef0]
  · intro b y hy
    have hexp : S.hT (f0 b + ∑ k, cc k b • e k) y = S.hT (f0 b) y + ∑ k, star (cc k b) * S.hT (e k) y := by
      simp [map_sum, starRingEnd_apply]
    rw [hexp]
    exact PI.SRW.fi_add (hf0Λ b y hy) (fi_sum _ (fun k => hterm k b y hy))
end Formalism.L2.SG.Pf.LatEx
