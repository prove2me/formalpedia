-- Prove2me | solution 1 for UpperTheory.V.HV.hostCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:14.741209+00:00
-- url     : https://prove2.me/submissions/e3d0f5f0-31fd-4d5b-be3a-afa3453c574b

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostLevel
import Definitions.hex_c7.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_76.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostCond
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_8b.hex_9f.Thm_KStar_Schema_IsCost_of_dvd
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
import Theorems.hex_e1.hex_fa.Thm_UpperTheory_V_Chr_levChange
import Theorems.hex_82.hex_55.Thm_UpperTheory_V_Chr_levGal
import Theorems.hex_0e.hex_b0.Thm_UpperTheory_V_HV_hostLevel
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem unitsMap_unitOfCoprime_coe_eq {n m : ℕ} (hd : m ∣ n) (c : ℕ) (hc : c.Coprime n) :
    ((ZMod.unitsMap hd (ZMod.unitOfCoprime c hc) : (ZMod m)ˣ) : ZMod m) = c := by
  simp [ZMod.unitsMap, ZMod.coe_unitOfCoprime, ZMod.castHom_apply, ZMod.cast_natCast hd]
private theorem exists_coprime_modEq_of_modEq_one_div {N p R w : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hpN : p ∣ N)
    (hR : R ∣ N) (hPR : ordProj[p] N ∣ R) (hw : w ≡ 1 [MOD R / p]) (hwp : w.Coprime p) :
    ∃ c, c ≡ w [MOD R] ∧ c ≡ 1 [MOD N / p] ∧ c.Coprime N := by
  set P := ordProj[p] N with hPdef
  set K := ordCompl[p] N with hKdef
  have hPK : P * K = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hPpos : 0 < P := pow_pos hp.pos _
  have hcop : P.Coprime K := (Nat.coprime_ordCompl hp hN).pow_left _
  have hpP : p ∣ P := dvd_pow_self p (hp.factorization_pos_of_dvd hN hpN).ne'
  obtain ⟨c, hcP, hcK⟩ := Nat.chineseRemainder hcop w 1
  have hRP : R = P * (R / P) := (Nat.mul_div_cancel' hPR).symm
  have hRPK : R / P ∣ K := by
    have : P * (R / P) ∣ P * K := by rw [← hRP, hPK]; exact hR
    exact Nat.dvd_of_mul_dvd_mul_left hPpos this
  have hRPp : R / P ∣ R / p := by
    apply Nat.dvd_div_of_mul_dvd
    calc p * (R / P) ∣ P * (R / P) := mul_dvd_mul_right hpP _
      _ = R := hRP.symm
  refine ⟨c, ?_, ?_, ?_⟩
  · rw [hRP]
    refine (Nat.modEq_and_modEq_iff_modEq_mul (hcop.coprime_dvd_right hRPK)).1 ⟨hcP, ?_⟩
    exact ((hcK.of_dvd hRPK).trans (hw.of_dvd hRPp).symm)
  · have hNp : N / p = (P / p) * K := by
      rw [Nat.div_mul_right_comm hpP, hPK]
    have hPpK : (P / p).Coprime K := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hpP)
    rw [hNp]
    refine (Nat.modEq_and_modEq_iff_modEq_mul hPpK).1 ⟨?_, hcK⟩
    have h1 : P / p ∣ P := Nat.div_dvd_of_dvd hpP
    have h2 : P / p ∣ R / p := Nat.div_dvd_div hpP hPR
    exact (hcP.of_dvd h1).trans (hw.of_dvd h2)
  · rw [← hPK]
    refine Nat.Coprime.mul_right ?_ ?_
    · have : c.gcd P = w.gcd P := hcP.gcd_eq
      rw [Nat.Coprime, this]
      exact Nat.Coprime.pow_right _ hwp
    · have : c.gcd K = (1 : ℕ).gcd K := hcK.gcd_eq
      rw [Nat.Coprime, this, Nat.gcd_one_left]
private theorem subgroup_eq_of_chr_hasLevel (E : Type) [Field E] [NumberField E] (L : ℕ) [NeZero L]
    (H₁ H₂ : Subgroup (ZMod L)ˣ) (h₁ : Chr.HasLevel E L H₁) (h₂ : Chr.HasLevel E L H₂) :
    H₁ = H₂ := by
  haveI : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.instIsAlgClosure ℚ
    all_goals first | rfl | exact Subsingleton.elim _ _
  let f : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  letI : Algebra E (AlgebraicClosure ℚ) := f.toRingHom.toAlgebra
  have e1 := ((Chr.levGal E L H₁ h₁).2.2 (AlgebraicClosure ℚ)).1
  have e2 := ((Chr.levGal E L H₂ h₂).2.2 (AlgebraicClosure ℚ)).1
  have e3 : Chr.levH ℚ (AlgebraicClosure ℚ) H₁ = Chr.levH ℚ (AlgebraicClosure ℚ) H₂ :=
    e1.symm.trans e2
  exact Subgroup.comap_injective (Chr.clsOnto (AlgebraicClosure ℚ) L).1 e3
private theorem exists_coprime_modEq_one_chi_ne_one_of_primitive {Q p : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (hχ : χ.IsPrimitive) (hp : p.Prime) (hpQ : p ∣ Q) :
    ∃ w : ℕ, w.Coprime Q ∧ w ≡ 1 [MOD Q / p] ∧ χ (w : ZMod Q) ≠ 1 := by
  by_contra hcon
  push_neg at hcon
  have hd : Q / p ∣ Q := Nat.div_dvd_of_dvd hpQ
  have hft : χ.FactorsThrough (Q / p) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hu' : ((ZMod.unitsMap hd u : (ZMod (Q / p))ˣ) : ZMod (Q / p)) = 1 := by simp [hu]
    have hval : (((u : ZMod Q).val : ℕ) : ZMod (Q / p)) = ((1 : ℕ) : ZMod (Q / p)) := by
      rw [Nat.cast_one, ← hu']
      show _ = ZMod.cast (u : ZMod Q)
      rw [ZMod.cast_eq_val]
    have hmod : (u : ZMod Q).val ≡ 1 [MOD Q / p] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hval
    have h1 := hcon _ (ZMod.val_coe_unit_coprime u) hmod
    rw [ZMod.natCast_zmod_val] at h1
    ext
    simp [MulChar.coe_toUnitHom, h1]
  have hle : χ.conductor ≤ Q / p :=
    Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft)
  rw [(DirichletCharacter.isPrimitive_def χ).1 hχ] at hle
  have hlt : Q / p < Q := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne Q)) hp.one_lt
  omega
private theorem unitOfCoprime_not_mem_host_H_of_cond (h : Host) (c : ℕ) (hc : c.Coprime h.N)
    (hcond : ((c : ZMod (2 ^ (h.ex + 2))) ≠ 1 ∧ (c : ZMod (2 ^ (h.ex + 2))) ≠ -1) ∨
      h.chi.χ (c : ZMod h.chi.N) ≠ 1 ∨ (c : ZMod h.q1) = -1 ∨ (c : ZMod h.d) = -1) :
    ZMod.unitOfCoprime c hc ∉ h.H := by
  obtain ⟨hq1, hq18, hdp, hd16, -⟩ := h.pair
  intro hmem
  simp only [Host.H, Subgroup.mem_inf, Subgroup.mem_comap] at hmem
  obtain ⟨⟨⟨h2, hχ⟩, hsq1⟩, hsqd⟩ := hmem
  rcases hcond with ⟨hne1, hne2⟩ | hχc | hc1 | hcd
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
    have hv := congrArg Units.val hk
    rw [unitsMap_unitOfCoprime_coe_eq] at hv
    rcases Int.even_or_odd k with he | ho
    · rw [he.neg_one_zpow] at hv
      exact hne1 (by simpa using hv.symm)
    · rw [ho.neg_one_zpow] at hv
      exact hne2 (by simpa using hv.symm)
  · rw [MonoidHom.mem_ker] at hχ
    have hv := congrArg Units.val hχ
    rw [MulChar.coe_toUnitHom, unitsMap_unitOfCoprime_coe_eq] at hv
    exact hχc (by simpa using hv)
  · obtain ⟨y, hy⟩ := hsq1
    have hv := congrArg Units.val hy
    rw [unitsMap_unitOfCoprime_coe_eq, hc1] at hv
    haveI := Fact.mk hq1
    have hs : IsSquare (-1 : ZMod h.q1) := ⟨(y : ZMod h.q1), by rw [← hv]; simp [sq]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.1 hs) (by omega)
  · obtain ⟨y, hy⟩ := hsqd
    have hv := congrArg Units.val hy
    rw [unitsMap_unitOfCoprime_coe_eq, hcd] at hv
    haveI := Fact.mk hdp
    have hs : IsSquare (-1 : ZMod h.d) := ⟨(y : ZMod h.d), by rw [← hv]; simp [sq]⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.1 hs) (by omega)
private theorem exists_modEq_one_unitOfCoprime_not_mem_host_H (h : Host) (p : ℕ) (hp : p.Prime) (hpN : p ∣ h.N) :
    ∃ c : ℕ, ∃ hc : c.Coprime h.N, c ≡ 1 [MOD h.N / p] ∧ ZMod.unitOfCoprime c hc ∉ h.H := by
  obtain ⟨hq1, hq18, hdp, hd16, hcop⟩ := h.pair
  have hNdef : h.N = (2 ^ (h.ex + 2)).lcm h.q * (h.q1 * h.d) := rfl
  have hN0 : h.N ≠ 0 := (Host.N_pos h).ne'
  haveI := h.chi.ne
  have hq0 : h.q ≠ 0 := NeZero.ne h.chi.N
  have hq10 : h.q1 ≠ 0 := hq1.ne_zero
  have hd0 : h.d ≠ 0 := hdp.ne_zero
  have h20 : 2 ^ (h.ex + 2) ≠ 0 := by positivity
  have hA0 : (2 ^ (h.ex + 2)).lcm h.q ≠ 0 := Nat.lcm_ne_zero h20 hq0
  have he2 := h.two_le
  suffices key : ∃ R w : ℕ, R ∣ h.N ∧ ordProj[p] h.N ∣ R ∧ w ≡ 1 [MOD R / p] ∧ w.Coprime p ∧
      ∀ c, c ≡ w [MOD R] → ((c : ZMod (2 ^ (h.ex + 2))) ≠ 1 ∧ (c : ZMod (2 ^ (h.ex + 2))) ≠ -1) ∨
        h.chi.χ (c : ZMod h.chi.N) ≠ 1 ∨ (c : ZMod h.q1) = -1 ∨ (c : ZMod h.d) = -1 by
    obtain ⟨R, w, hR, hPR, hw, hwp, hgood⟩ := key
    obtain ⟨c, hcR, hc1, hcN⟩ := exists_coprime_modEq_of_modEq_one_div hp hN0 hpN hR hPR hw hwp
    exact ⟨c, hcN, hc1, unitOfCoprime_not_mem_host_H_of_cond h c hcN (hgood c hcR)⟩
  have hAN : (2 ^ (h.ex + 2)).lcm h.q ∣ h.N := by rw [hNdef]; exact dvd_mul_right _ _
  have hqN : h.q ∣ h.N := (Nat.dvd_lcm_right _ _).trans hAN
  have h2N : 2 ^ (h.ex + 2) ∣ h.N := (Nat.dvd_lcm_left _ _).trans hAN
  have hq1N : h.q1 ∣ h.N := by rw [hNdef]; exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hdN : h.d ∣ h.N := by rw [hNdef]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hv : ∀ r, h.N.factorization r = max ((2 ^ (h.ex + 2)).factorization r) (h.q.factorization r)
      + h.q1.factorization r + h.d.factorization r := by
    intro r
    rw [hNdef, Nat.factorization_mul hA0 (mul_ne_zero hq10 hd0), Nat.factorization_mul hq10 hd0,
      Nat.factorization_lcm h20 hq0]
    simp [add_assoc]
  have hodd : ∀ r, r.Prime → r ≠ 2 → ¬ r ∣ 2 ^ (h.ex + 2) := by
    intro r hr hr2 hdv
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow hdv))
  have hq1q : ¬ h.q1 ∣ h.q := by
    intro hdv
    have : Nat.Coprime h.q1 h.chi.N := hcop.coprime_dvd_left (dvd_mul_right _ _)
    exact hq1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hdv)
  have hdq : ¬ h.d ∣ h.q := by
    intro hdv
    have : Nat.Coprime h.d h.chi.N := hcop.coprime_dvd_left (dvd_mul_left _ _)
    exact hdp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hdv)
  have hq1d : h.q1 ≠ h.d := by omega
  have hone : ∀ r, r.Prime → r % 4 = 3 → ¬ r ∣ h.q → (r = h.q1 ∨ r = h.d) →
      ∃ R w : ℕ, R ∣ h.N ∧ ordProj[r] h.N ∣ R ∧ w ≡ 1 [MOD R / r] ∧ w.Coprime r ∧
      ∀ c, c ≡ w [MOD R] → (c : ZMod r) = -1 := by
    intro r hr hr4 hrq hrr
    have hr2 : r ≠ 2 := by omega
    have hvr : h.N.factorization r = 1 := by
      rw [hv r, Nat.factorization_eq_zero_of_not_dvd (hodd r hr hr2),
        Nat.factorization_eq_zero_of_not_dvd hrq]
      rcases hrr with rfl | rfl
      · rw [hr.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
        · simp
        · intro hdv
          exact hq1d ((Nat.prime_dvd_prime_iff_eq hr hdp).1 hdv)
      · rw [hr.factorization_self, Nat.factorization_eq_zero_of_not_dvd]
        · simp
        · intro hdv
          exact hq1d ((Nat.prime_dvd_prime_iff_eq hr hq1).1 hdv).symm
    refine ⟨r, r - 1, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hrr with rfl | rfl
      · exact hq1N
      · exact hdN
    · rw [hvr, pow_one]
    · rw [Nat.div_self hr.pos]
      exact Nat.modEq_one
    · refine (hr.coprime_iff_not_dvd.2 ?_).symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · intro c hc
      rw [(ZMod.natCast_eq_natCast_iff c (r - 1) r).2 hc, Nat.cast_sub hr.one_le, Nat.cast_one,
        ZMod.natCast_self, zero_sub]
  by_cases hpq1 : p = h.q1
  · subst hpq1
    obtain ⟨R, w, a1, a2, a3, a4, a5⟩ := hone h.q1 hq1 (by omega) hq1q (Or.inl rfl)
    exact ⟨R, w, a1, a2, a3, a4, fun c hc ↦ Or.inr (Or.inr (Or.inl (a5 c hc)))⟩
  by_cases hpd : p = h.d
  · subst hpd
    obtain ⟨R, w, a1, a2, a3, a4, a5⟩ := hone h.d hdp (by omega) hdq (Or.inr rfl)
    exact ⟨R, w, a1, a2, a3, a4, fun c hc ↦ Or.inr (Or.inr (Or.inr (a5 c hc)))⟩
  have hpq1' : h.q1.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hdv ↦ hpq1 ((Nat.prime_dvd_prime_iff_eq hp hq1).1 hdv))
  have hpd' : h.d.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hdv ↦ hpd ((Nat.prime_dvd_prime_iff_eq hp hdp).1 hdv))
  have hvp := hv p
  rw [hpq1', hpd'] at hvp
  have hpos : 0 < h.N.factorization p := hp.factorization_pos_of_dvd hN0 hpN
  by_cases hle : h.N.factorization p ≤ h.q.factorization p
  · have hpq : p ∣ h.q := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨w, hwq, hw1, hwχ⟩ := exists_coprime_modEq_one_chi_ne_one_of_primitive h.chi.χ h.chi.prim hp hpq
    refine ⟨h.q, w, hqN, (hp.pow_dvd_iff_le_factorization hq0).2 hle, hw1,
      hwq.coprime_dvd_right hpq, fun c hc ↦ Or.inr (Or.inl ?_)⟩
    rw [(ZMod.natCast_eq_natCast_iff c w h.q).2 hc]
    exact hwχ
  · have h2pos : 0 < (2 ^ (h.ex + 2)).factorization p := by omega
    have hp2 : p = 2 := by
      by_contra hp2
      rw [Nat.factorization_eq_zero_of_not_dvd (hodd p hp hp2)] at h2pos
      exact lt_irrefl 0 h2pos
    subst hp2
    have h2f : (2 ^ (h.ex + 2)).factorization 2 = h.ex + 2 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self]
      simp
    have hv2 : h.N.factorization 2 = h.ex + 2 := by omega
    have hpow : 2 ^ (h.ex + 2) = 2 ^ (h.ex + 1) * 2 := by ring
    have ht : 2 ≤ 2 ^ (h.ex + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (h.ex + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨2 ^ (h.ex + 2), 1 + 2 ^ (h.ex + 1), h2N, by rw [hv2], ?_, ?_, ?_⟩
    · rw [hpow, Nat.mul_div_cancel _ (by norm_num)]
      exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simp)).symm
    · refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 ?_)
      rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega : h.ex + 1 ≠ 0))]
      norm_num
    · intro c hc
      left
      rw [(ZMod.natCast_eq_natCast_iff c _ _).2 hc]
      constructor
      · intro heq
        have h1 := (ZMod.natCast_eq_natCast_iff' (1 + 2 ^ (h.ex + 1)) 1 (2 ^ (h.ex + 2))).1
          (by rw [heq, Nat.cast_one])
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · intro heq
        have h0 : (((1 + 2 ^ (h.ex + 1)) + 1 : ℕ) : ZMod (2 ^ (h.ex + 2))) = 0 := by
          have heq' : ((1 : ZMod (2 ^ (h.ex + 2))) + 2 ^ (h.ex + 1)) = -1 := by exact_mod_cast heq
          push_cast
          rw [heq']
          ring
        rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd (by omega) h0
        have ht4 : 4 ≤ 2 ^ (h.ex + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (h.ex + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (h : Host) (E : Type) [Field E] [NumberField E], IsChiField h.chi h.ex h.q1 h.d E → condF E = h.N := by
  intro h E _ _ hE
  have hL := hostLevel h E hE
  have hN0 : h.N ≠ 0 := (Host.N_pos h).ne'
  have hmem : h.N ∈ {N : ℕ | 0 < N ∧ Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ)} := by
    obtain ⟨j, ζ, -, -⟩ := hL
    exact ⟨Host.N_pos h, ⟨j⟩⟩
  have key : ∀ M, 0 < M → Nonempty (E →ₐ[ℚ] CyclotomicField M ℚ) → h.N ∣ M := by
    intro M hM hf
    haveI : NeZero M := ⟨hM.ne'⟩
    by_contra hnd
    rw [← Nat.factorization_le_iff_dvd hN0 hM.ne'] at hnd
    obtain ⟨p, hp⟩ : ∃ p, M.factorization p < h.N.factorization p := by
      by_contra hcon
      push_neg at hcon
      exact hnd (Finsupp.le_def.2 hcon)
    have hpp : p.Prime := by
      by_contra hnp
      simp [Nat.factorization_eq_zero_of_not_prime _ hnp] at hp
    have hpN : p ∣ h.N := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨c, hc, hc1, hcH⟩ := exists_modEq_one_unitOfCoprime_not_mem_host_H h p hpp hpN
    obtain ⟨H', hH'⟩ := (Chr.levChange E M).1 hf
    have hL0 : M.lcm h.N ≠ 0 := Nat.lcm_ne_zero hM.ne' hN0
    haveI : NeZero (M.lcm h.N) := ⟨hL0⟩
    have hML : M ∣ M.lcm h.N := Nat.dvd_lcm_left _ _
    have hNL : h.N ∣ M.lcm h.N := Nat.dvd_lcm_right _ _
    have h1 := ((Chr.levChange E (M.lcm h.N)).2 M hML H').1 hH'
    have h2 := ((Chr.levChange E (M.lcm h.N)).2 h.N hNL h.H).1 hL
    have heq := subgroup_eq_of_chr_hasLevel E (M.lcm h.N) _ _ h1 h2
    have hLfac : (M.lcm h.N).factorization p = h.N.factorization p := by
      rw [Nat.factorization_lcm hM.ne' hN0, Finsupp.sup_apply, sup_eq_right.2 hp.le]
    have hPN : ordProj[p] (M.lcm h.N) ∣ h.N := by
      rw [hLfac]
      exact Nat.ordProj_dvd _ _
    have hcp : c.Coprime p := hc.coprime_dvd_right hpN
    have hpL : p ∣ M.lcm h.N := hpN.trans hNL
    obtain ⟨v, hvN, hv1, hvL⟩ := exists_coprime_modEq_of_modEq_one_div hpp hL0 hpL hNL hPN hc1 hcp
    have hLp0 : M.lcm h.N / p ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hpL) hpp.pos).ne'
    have hMLp : M ∣ M.lcm h.N / p := by
      rw [← Nat.factorization_le_iff_dvd hM.ne' hLp0, Nat.factorization_div hpL, hpp.factorization]
      intro r
      have hMr := (Nat.factorization_le_iff_dvd hM.ne' hL0).2 hML r
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with hr
      · subst hr
        omega
      · omega
    have hV1 : ZMod.unitOfCoprime v hvL ∈ Subgroup.comap (ZMod.unitsMap hML) H' := by
      rw [Subgroup.mem_comap]
      have hone : ZMod.unitsMap hML (ZMod.unitOfCoprime v hvL) = 1 := by
        apply Units.ext
        rw [unitsMap_unitOfCoprime_coe_eq, Units.val_one, ← Nat.cast_one]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (hv1.of_dvd hMLp)
      rw [hone]
      exact one_mem _
    rw [heq, Subgroup.mem_comap] at hV1
    have hmap : ZMod.unitsMap hNL (ZMod.unitOfCoprime v hvL) = ZMod.unitOfCoprime c hc := by
      apply Units.ext
      rw [unitsMap_unitOfCoprime_coe_eq, ZMod.coe_unitOfCoprime]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hvN
    rw [hmap] at hV1
    exact hcH hV1
  show sInf {N : ℕ | 0 < N ∧ Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ)} = h.N
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨hpos, hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  exact Nat.le_of_dvd hpos (key _ hpos hf)
end UpperTheory.V.HV
