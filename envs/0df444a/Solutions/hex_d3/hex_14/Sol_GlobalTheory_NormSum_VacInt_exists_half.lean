-- Prove2me | solution 1 for GlobalTheory.NormSum.VacInt.exists_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:01:47.017054+00:00
-- url     : https://prove2.me/submissions/85b919f7-779b-4615-9e60-2d8929cc9003

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_01.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseOneAddPreservingAdelicCompletion
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.VacInt
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.NormSum.VacInt
theorem _root_.solution (c : E ≃ₐ[ℚ] E) (hcc : c * c = 1) {q : ℕ} (hq : q ≠ 0)
    (h : ∀ P : Ideal (𝓞 E), P.IsPrime → (q : 𝓞 E) ∈ P → c • P ≠ P) :
    ∃ a r s : 𝓞 E, a * c • a = q * r ∧ a + c • a = 1 + q * s := by
  classical
  have hq0 : (q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hI : Ideal.span {(q : 𝓞 E)} ≠ ⊥ := by simpa using hq
  have hinv : ∀ x : 𝓞 E, c • c • x = x := fun x => by rw [smul_smul, hcc, one_smul]
  have hinvI : ∀ x : Ideal (𝓞 E), c • c • x = x := fun x => by rw [smul_smul, hcc, one_smul]
  have hmem : ∀ (P : Ideal (𝓞 E)) (x : 𝓞 E), c • x ∈ P ↔ x ∈ c • P := by
    intro P x
    conv_lhs => rw [← hinvI P]
    exact Ideal.smul_mem_pointwise_smul_iff
  have hcq : c • (q : 𝓞 E) = q := map_natCast (MulSemiringAction.toRingHom _ (𝓞 E) c) q
  obtain ⟨o, -⟩ := exists_wellOrder (Ideal (𝓞 E))
  let lt : Ideal (𝓞 E) → Ideal (𝓞 E) → Prop := o.lt
  let T : Finset (HeightOneSpectrum (𝓞 E)) := (Ideal.finite_factors hI).toFinset
  have hT : ∀ P : Ideal (𝓞 E), (hP : P.IsPrime) → (hqP : (q : 𝓞 E) ∈ P) →
      ∃ v ∈ T, v.asIdeal = P := by
    intro P hP hqP
    refine ⟨⟨P, hP, fun h0 => hq0 (by simpa [h0] using hqP)⟩, ?_, rfl⟩
    simp [T, Ideal.dvd_span_singleton, hqP]
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v => v.asIdeal) (fun _ => 1)
    (fun v _ => v.prime) (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h))
    (fun v => if lt v.1.asIdeal (c • v.1.asIdeal) then 1 else 0)
  have ha' : ∀ P : Ideal (𝓞 E), P.IsPrime → (q : 𝓞 E) ∈ P →
      a - (if lt P (c • P) then 1 else 0) ∈ P := by
    intro P hP hqP
    obtain ⟨v, hv, rfl⟩ := hT P hP hqP
    simpa using ha v hv
  have key : ∀ P : Ideal (𝓞 E), P.IsPrime → (q : 𝓞 E) ∈ P →
      (a - 1 ∈ P ∧ c • a ∈ P) ∨ (a ∈ P ∧ c • a - 1 ∈ P) := by
    intro P hP hqP
    have h1 := ha' P hP hqP
    have h2 := ha' (c • P) (Ideal.IsPrime.smul c) (by rw [← hmem, hcq]; exact hqP)
    rw [hinvI, ← hmem, smul_sub] at h2
    rcases @lt_trichotomy _ o P (c • P) with hl | hl | hl
    · left
      rw [if_pos hl] at h1
      rw [if_neg (@not_lt_of_gt _ o.toPreorder _ _ hl), smul_zero, sub_zero] at h2
      exact ⟨h1, h2⟩
    · exact absurd hl.symm (h P hP hqP)
    · right
      rw [if_neg (@not_lt_of_gt _ o.toPreorder _ _ hl), sub_zero] at h1
      rw [if_pos hl, smul_one] at h2
      exact ⟨h1, h2⟩
  have hrad : a * c • a ∈ (Ideal.span {(q : 𝓞 E)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hle, hP⟩
    rcases key P hP (hle (Ideal.mem_span_singleton_self _)) with h | h
    · exact Ideal.mul_mem_left _ _ h.2
    · exact Ideal.mul_mem_right _ _ h.1
  obtain ⟨n, hn⟩ := hrad
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.pow_mem_of_pow_mem _ hn (Nat.le_succ n))
  have hcop : Ideal.span {(q : 𝓞 E), a ^ (n + 1) + (c • a) ^ (n + 1)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hqP : (q : 𝓞 E) ∈ P := hle (Ideal.subset_span (by simp))
    have ht : a ^ (n + 1) + (c • a) ^ (n + 1) ∈ P := hle (Ideal.subset_span (by simp))
    have aux : ∀ x y : 𝓞 E, x - 1 ∈ P → y ∈ P → x ^ (n + 1) + y ^ (n + 1) ∈ P → False := by
      intro x y hx hy hxy
      have h1 : x ^ (n + 1) ∈ P := by
        have := P.sub_mem hxy (P.pow_mem_of_mem hy _ (Nat.succ_pos n))
        simpa using this
      have h2 := P.sub_mem (hP.isPrime.mem_of_pow_mem _ h1) hx
      exact hP.ne_top (P.eq_top_iff_one.2 (by simpa using h2))
    rcases key P hP.isPrime hqP with h | h
    · exact aux _ _ h.1 h.2 ht
    · exact aux _ _ h.2 h.1 (by rwa [add_comm])
  obtain ⟨u, b, hub⟩ := Ideal.mem_span_pair.1 (hcop ▸ Submodule.mem_top : (1 : 𝓞 E) ∈ _)
  have hub' := congrArg (fun x => c • x) hub
  simp only [smul_add, smul_mul', smul_pow', hinv, hcq, smul_one] at hub'
  refine ⟨a ^ (n + 1) * b, r * b * c • b, -u + (c • a) ^ (n + 1) * (u * c • b - (c • u) * b), ?_, ?_⟩
  · rw [smul_mul', smul_pow']
    rw [mul_pow, Nat.succ_eq_add_one] at hr
    linear_combination (b * c • b) * hr
  · rw [smul_mul', smul_pow']
    linear_combination hub + (c • a) ^ (n + 1) * (b * hub' - c • b * hub)
end GlobalTheory.NormSum.VacInt
