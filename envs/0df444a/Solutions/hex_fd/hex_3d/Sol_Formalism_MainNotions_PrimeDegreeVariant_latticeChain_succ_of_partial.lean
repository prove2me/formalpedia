-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.latticeChain_succ_of_partial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:54:26.969229+00:00
-- url     : https://prove2.me/submissions/08e2807f-baae-4f6c-ae0e-4bf67b3af009

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_30.hex_fe.Thm_Formalism_MainNotions_PrimeDegreeVariant_nbar_pos
import Theorems.hex_09.hex_68.Thm_Formalism_MainNotions_PrimeDegreeVariant_card_sigmaPl
import Theorems.hex_34.hex_10.Thm_Formalism_MainNotions_PrimeDegreeVariant_nbar_eq
import Theorems.hex_61.hex_9f.Thm_Formalism_MainNotions_PrimeDegreeVariant_prod_near_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (Y : Prov D X) (C : ℝ) (hC : 8 ≤ C) (hL : LocalMultiplicityFactor Y) (hg : LevelRatioBound D) : PointsLemma Y C := by
  intro lab hl s hs
  obtain ⟨n0, nSh, h0, hSh, hloc⟩ := hL lab hl
  refine ⟨by rw [h0 s]; exact Finset.prod_eq_one fun kv _ => (hloc s hs kv).1, ?_⟩
  have hnb : 0 < nbar D := nbar_pos D
  have hmpos : (0 : ℝ) < ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos)
  have hr1 : 1 ≤ D.R.r := by
    unfold Ranks.r
    have := D.R.two_le_m
    omega
  have hg' : 4 * D.R.f * D.R.r ≤ min (D.host.g 0) (D.host.g 1) := hg
  rw [hSh s]
  rcases Nat.eq_zero_or_pos D.R.f with hf | hf
  · have hcard : Fintype.card (Σ k : Fin 2, D.nd.PlG k) = 0 := by rw [card_sigmaPl, hf]
    haveI : IsEmpty (Σ k : Fin 2, D.nd.PlG k) := Fintype.card_eq_zero_iff.mp hcard
    have hnb1 : nbar D = 1 := by
      rw [← nbar_eq]
      simp
    have hfrg : frg D = 0 := by
      unfold frg
      rw [hf]
      simp
    simp [hnb1, hfrg]
  · have hmin : ∀ k : Fin 2, min (D.host.g 0) (D.host.g 1) ≤ D.host.g k := by
      intro k
      fin_cases k
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hrg : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), D.R.r ≤ D.host.g kv.1 := by
      intro kv
      have h4 : D.R.r ≤ 4 * D.R.f * D.R.r := by nlinarith
      exact le_trans h4 (le_trans hg' (hmin kv.1))
    have hmR : ∀ kv : (Σ k : Fin 2, D.nd.PlG k),
        ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) ≤ (D.host.g kv.1 : ℝ) :=
      fun kv => Nat.cast_le.mpr (hmin kv.1)
    have hr1R : (1 : ℝ) ≤ (D.R.r : ℝ) := Nat.one_le_cast.mpr hr1
    have hqpos : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), (0 : ℝ) < (D.host.g kv.1 : ℝ) :=
      fun kv => Nat.cast_pos.mpr (D.host.g_prime kv.1).pos
    have hg'R : ((4 * D.R.f * D.R.r : ℕ) : ℝ) ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hg'
    have e4 : ((4 * D.R.f * D.R.r : ℕ) : ℝ) = 4 * (D.R.f : ℝ) * D.R.r := by push_cast; ring
    rw [e4] at hg'R
    set m : ℝ := ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) with hmdef
    set x : ℝ := (2 * (D.R.r : ℝ) - 1) / m with hxdef
    have hx0 : 0 ≤ x := div_nonneg (by linarith) hmpos.le
    have ha : ∀ kv ∈ (Finset.univ : Finset (Σ k : Fin 2, D.nd.PlG k)),
        1 - x ≤ (nSh s kv : ℝ) / (D.host.g kv.1 : ℝ) ^ D.R.k ∧
          (nSh s kv : ℝ) / (D.host.g kv.1 : ℝ) ^ D.R.k ≤ 1 + x := by
      intro kv _
      obtain ⟨hlo, hhi⟩ := (hloc s hs kv).2 (hrg kv)
      have hqk : (0 : ℝ) < (D.host.g kv.1 : ℝ) ^ D.R.k := pow_pos (hqpos kv) _
      have hinv1 : 1 / (D.host.g kv.1 : ℝ) ≤ x := by
        rw [hxdef, div_le_div_iff₀ (hqpos kv) hmpos]
        nlinarith [hmR kv, hqpos kv,
          mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * D.R.r - 1 by linarith) (hqpos kv).le]
      have hinv2 : (2 * (D.R.r : ℝ) - 1) / (D.host.g kv.1 : ℝ) ≤ x := by
        rw [hxdef]
        exact div_le_div_of_nonneg_left (by linarith) hmpos (hmR kv)
      constructor
      · rw [le_div_iff₀ hqk]
        nlinarith [mul_le_mul_of_nonneg_right hinv1 hqk.le]
      · rw [div_le_iff₀ hqk]
        nlinarith [mul_le_mul_of_nonneg_right hinv2 hqk.le]
    have hcardR : ((Finset.univ : Finset (Σ k : Fin 2, D.nd.PlG k)).card : ℝ) = 2 * (D.R.f : ℝ) := by
      rw [Finset.card_univ, card_sigmaPl]
      push_cast
      ring
    have hnx : ((Finset.univ : Finset (Σ k : Fin 2, D.nd.PlG k)).card : ℝ) * x ≤ 1 := by
      rw [hcardR, hxdef, mul_div_assoc', div_le_one hmpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) D.R.f]
    have hprod := prod_near_one Finset.univ (fun kv => (nSh s kv : ℝ) / (D.host.g kv.1 : ℝ) ^ D.R.k) x hx0 hnx ha
    rw [hcardR] at hprod
    have hsplit : ((∏ kv, nSh s kv : ℕ) : ℝ) =
        (∏ kv, (nSh s kv : ℝ) / (D.host.g kv.1 : ℝ) ^ D.R.k) * nbar D := by
      rw [← nbar_eq, ← Finset.prod_mul_distrib, Nat.cast_prod]
      refine Finset.prod_congr rfl fun kv _ => ?_
      rw [div_mul_cancel₀]
      exact (pow_pos (hqpos kv) _).ne'
    have hfrgE : frg D = (D.R.f : ℝ) * D.R.r / m := rfl
    have hfrg : 2 * (2 * (D.R.f : ℝ)) * x ≤ C * frg D := by
      rw [hfrgE, hxdef]
      rw [show 2 * (2 * (D.R.f : ℝ)) * ((2 * D.R.r - 1) / m) = (4 * D.R.f * (2 * D.R.r - 1)) / m by ring,
        show C * ((D.R.f : ℝ) * D.R.r / m) = (C * D.R.f * D.R.r) / m by ring]
      refine div_le_div_of_nonneg_right ?_ hmpos.le
      have hfr : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hC hfr, Nat.cast_nonneg (α := ℝ) D.R.f]
    rw [hsplit, ← sub_one_mul, abs_mul, abs_of_pos hnb]
    calc |(∏ kv, (nSh s kv : ℝ) / (D.host.g kv.1 : ℝ) ^ D.R.k) - 1| * nbar D
        ≤ (2 * (2 * (D.R.f : ℝ)) * x) * nbar D := mul_le_mul_of_nonneg_right hprod hnb.le
      _ ≤ (C * frg D) * nbar D := mul_le_mul_of_nonneg_right hfrg hnb.le
end Formalism.MainNotions.PrimeDegreeVariant
