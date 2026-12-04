-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LemB.V0.det_basis_change_mem_prime_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:08:15.758659+00:00
-- url     : https://prove2.me/submissions/5c05b2fb-564b-43a6-ad30-44d56e8dc135

import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_b2.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_ValuationDetBasisChangeZero
import Theorems.hex_70.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_LemB_V0_residue_nat_ne_zero_level_zero
import Theorems.hex_4f.hex_3b.Thm_Formalism_L2_GlobalTheoryTheory_LemB_V0_not_T_dvd_finset_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4a.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_bwL_lcInt0
import Theorems.hex_cc.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_col_loc
import Theorems.hex_48.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mulVec_col
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB Formalism.L2.GlobalTheoryTheory.LemB.V0
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LemB.V0
theorem _root_.solution (Tt : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (v : (D.mem u).A.vT)
    (i : ℕ) (hi : i ≤ D.R.m) (h0 : i = 0) (c : (D.mem u).C.cls i) (B B' : GL (Fin (D.R.N i)) D.host.E)
    (hB : IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B)
    (hB' : IsLocBasis (D.mem u).A.T (Lk Tt.atT i hi v c : Set _) B') :
    ∃ (S : ℕ) (x : 𝓞 D.host.E), ¬ (D.mem u).A.T ∣ S ∧ Tt.atT.res v x = 0 ∧
      (x : D.host.E) = (S : D.host.E) ^ D.R.N i *
        (((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).det := by
  set M : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E := ((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) with hMdef
  have hLk : Lk Tt.atT i hi v c ≤ Ld D u i hi c := sup_le (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.bwL_lcInt0 D u Tt i hi h0 c) Submodule.smul_le_right
  have hone : ¬ (D.mem u).A.T ∣ 1 := (D.mem u).A.T_prime.not_dvd_one

  choose sk hsk hskL using fun k => bwD_col_loc D u w hw hB' k
  have hcolM : ∀ k a, (((B⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ
      (fun r => (B' : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r k)) a = M a k := by
    intro k a; rw [bwD_mulVec_col, ← Units.val_mul]
  have hco : ∀ k, ∃ s' : ℕ, ¬ (D.mem u).A.T ∣ s' ∧ ∀ a, ((s' * sk k : ℕ) : D.host.E) * M a k ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro k
    obtain ⟨s', hs', hm⟩ := (hB ((sk k : D.host.E) • fun r => (B' : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r k)).1
      ⟨1, hone, by rw [Nat.cast_one, one_smul]; exact hLk (hskL k)⟩
    refine ⟨s', hs', fun a => ?_⟩
    have := hm a
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcolM] at this
    rw [Nat.cast_mul, mul_assoc]; exact this
  choose s2 hs2 hs2m using hco
  set S : ℕ := ∏ k, s2 k * sk k with hSdef
  have hS : ¬ (D.mem u).A.T ∣ S :=
    not_T_dvd_finset_prod D u _ _ (fun k _ => by
      intro hd
      rcases (Nat.Prime.dvd_mul (D.mem u).A.T_prime).1 hd with h | h
      · exact hs2 k h
      · exact hsk k h)
  have hSM : ∀ a k, (S : D.host.E) * M a k ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro a k
    obtain ⟨q, hq⟩ : s2 k * sk k ∣ S := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    rw [hq, Nat.cast_mul, mul_comm ((s2 k * sk k : ℕ) : D.host.E), mul_assoc]
    exact Subring.mul_mem _ ⟨(q : 𝓞 D.host.E), map_natCast _ _⟩ (hs2m k a)
  choose m hm using hSM

  choose tb htb htbL using fun a => bwD_col_loc D u w hw hB a
  set t : ℕ := ∏ a, tb a with htdef
  have ht : ¬ (D.mem u).A.T ∣ t := not_T_dvd_finset_prod D u _ _ (fun a _ => htb a)
  have hbL : ∀ a, (t : D.host.E) • (fun r => (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r a) ∈ (Ld D u i hi c : Set _) := by
    intro a
    obtain ⟨q, hq⟩ : tb a ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    have h1 := (Ld D u i hi c).smul_mem (q : 𝓞 D.host.E) (htbL a)
    have e : (q : 𝓞 D.host.E) • ((tb a : D.host.E) • fun r => (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r a) =
        (t : D.host.E) • fun r => (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r a := by
      ext r
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hq, Nat.cast_mul, Algebra.smul_def,
        map_natCast]
      ring
    rw [← e]; exact h1
  set eb : Fin (D.R.N i) → ↥(Ld D u i hi c) := fun a => ⟨_, hbL a⟩ with hebdef
  set P := Tt.lv i hi h0
  set φ : Fin (D.R.N i) → (D.mem u).A.Fv v := fun a => (D.fm u).fv i v c (P.pr v c (eb a)) with hφdef

  have hexp : ∀ (z : Fin (D.R.N i) → D.host.E) (g : Fin (D.R.N i) → 𝓞 D.host.E) (s : ℕ),
      (∀ a, (algebraMap (𝓞 D.host.E) D.host.E (g a)) = (s : D.host.E) * (((B⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ z) a) →
      ((s * t : ℕ) : D.host.E) • z = ∑ a, (algebraMap (𝓞 D.host.E) D.host.E (g a)) • ((eb a : ↥(Ld D u i hi c)) : Fin (D.R.N i) → D.host.E) := by
    intro z g s hg
    set cz := ((B⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ z with hcz
    have hz : z = (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ cz := by
      rw [hcz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    ext r
    simp only [hebdef, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hg, Nat.cast_mul]
    have hzr : z r = ∑ x, (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r x * cz x := by
      conv_lhs => rw [hz]
      rfl
    rw [hzr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have hprS : ∀ (z : ↥(Ld D u i hi c)) (g : Fin (D.R.N i) → 𝓞 D.host.E) (s : ℕ),
      (∀ a, (algebraMap (𝓞 D.host.E) D.host.E (g a)) = (s : D.host.E) * (((B⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ z.1) a) →
      Tt.atT.res v ((s * t : ℕ) : 𝓞 D.host.E) * (D.fm u).fv i v c (P.pr v c z) = ∑ a, Tt.atT.res v (g a) * φ a := by
    intro z g s hg
    have hz : ((s * t : ℕ) : 𝓞 D.host.E) • z = ∑ a, g a • eb a := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      simp only [Submodule.coe_smul]
      rw [show ((s * t : ℕ) : 𝓞 D.host.E) • z.1 = ((s * t : ℕ) : D.host.E) • z.1 by
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]]
      rw [hexp z.1 g s hg]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Algebra.smul_def]; rfl
    have := congrArg (fun y => (D.fm u).fv i v c (P.pr v c y)) hz
    simp only [P.pr_smul, map_smul, map_sum, smul_eq_mul] at this
    exact this

  have hφ : φ ≠ 0 := by
    intro h0
    apply (D.fm u).fv_ne i v c
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := P.pr_surj v c y
    obtain ⟨s3, hs3, hs3m⟩ := (hB z.1).1 ⟨1, hone, by rw [Nat.cast_one, one_smul]; exact z.2⟩
    choose g hg using hs3m
    have h := hprS z g s3 (fun a => hg a)
    simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (residue_nat_ne_zero_level_zero D u Tt v _ (by
        intro hd
        rcases (Nat.Prime.dvd_mul (D.mem u).A.T_prime).1 hd with h | h
        · exact hs3 h
        · exact ht h))
    · rw [h1]; rfl

  have hrel : ∀ k, ∑ a, Tt.atT.res v (m a k) * φ a = 0 := by
    intro k
    have hg : ∀ a, algebraMap (𝓞 D.host.E) D.host.E ((sk k : 𝓞 D.host.E) * m a k) =
        (S : D.host.E) * (((B⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) *ᵥ
          ((sk k : D.host.E) • fun r => (B' : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r k)) a := by
      intro a
      rw [map_mul, map_natCast, hm a k, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hcolM]; ring
    have h := hprS ⟨_, hLk (hskL k)⟩ (fun a => (sk k : 𝓞 D.host.E) * m a k) S hg
    rw [((P.fv_ker v c ⟨_, hLk (hskL k)⟩).2 (hskL k)), mul_zero] at h
    simp only [map_mul, mul_assoc] at h
    rw [← Finset.mul_sum] at h
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 (residue_nat_ne_zero_level_zero D u Tt v _ (hsk k))
    · exact h1

  have hdetR : (Matrix.of fun a k => Tt.atT.res v (m a k)).det = 0 := by
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨φ, hφ, funext fun k => ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hrel k]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  refine ⟨S, (Matrix.of m).det, hS, ?_, ?_⟩
  · rw [RingHom.map_det]; exact hdetR
  · show algebraMap (𝓞 D.host.E) D.host.E (Matrix.of m).det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    have e : (Matrix.of m).map (algebraMap (𝓞 D.host.E) D.host.E) = (S : D.host.E) • M := by
      ext a k; simp [hm a k]
    rw [e, Matrix.det_smul, Fintype.card_fin]
end Formalism.L2.GlobalTheoryTheory.LemB.V0
