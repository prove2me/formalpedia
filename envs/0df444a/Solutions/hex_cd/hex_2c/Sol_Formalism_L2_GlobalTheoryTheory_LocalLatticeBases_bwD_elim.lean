-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_elim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:54.553715+00:00
-- url     : https://prove2.me/submissions/2a3d7cfc-a230-41cb-bea2-1f985c1a6ba4

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Theorems.hex_3e.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_one
import Theorems.hex_5d.hex_42.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_add
import Theorems.hex_a7.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_sub
import Theorems.hex_39.hex_05.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_mul
import Theorems.hex_c1.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_single
import Theorems.hex_71.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_Int_sum
import Theorems.hex_a4.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_gen_mem
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_sum_mem
import Theorems.hex_58.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_single_mul_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
section Gen
variable (O : Subring ℂ)
variable {O} {r : ℕ}
private lemma one_add_single_mul_one_add_single_eq_one {r : ℕ} (p q : Fin r) (c d : ℂ)
    (h : d + c + (if q = p then d * c else 0) = 0) :
    (1 + Matrix.single p q d) * (1 + Matrix.single p q c) = 1 := by
  have hdc : Matrix.single p q d * Matrix.single p q c =
      Matrix.single p q (if q = p then d * c else 0) := by
    ext x z
    rw [bwD_single_mul_apply]
    by_cases hx : x = p
    · by_cases hz : z = q
      · by_cases hqp : q = p
        · simp [Matrix.single_apply, hx, hz, hqp]
        · simp [Matrix.single_apply, hx, hz, hqp, Ne.symm hqp]
      · simp [Matrix.single_apply, hx, hz, Ne.symm hz]
    · simp [Matrix.single_apply, hx, Ne.symm hx]
  rw [add_mul, one_mul, mul_add, mul_one, hdc]
  generalize (if q = p then d * c else 0) = e at h ⊢
  ext x z
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs
  · linear_combination h
  · simp
end Gen
section Spec
open Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
end Spec
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hL : bwD_Loc O) (M : Matrix (Fin r) (Fin r) ℂ) (hM : bwD_Int O M)
    (hinv : ∃ M', bwD_Int O M' ∧ M' * M = 1) : M ∈ bwA_EO O r := by
  suffices key : ∀ n k, k + n = r → ∀ M : Matrix (Fin r) (Fin r) ℂ, bwD_Int O M →
      (∃ M', bwD_Int O M' ∧ M' * M = 1) →
      (∀ b c : Fin r, c.val < k → M b c = if b = c then 1 else 0) → M ∈ bwA_EO O r by
    exact key r 0 (zero_add r) M hM hinv (fun b c hc => absurd hc (Nat.not_lt_zero _))
  intro n
  induction n with
  | zero =>
    intro k hk M _ _ hstd
    have h1 : M = 1 := by
      ext b c
      rw [Matrix.one_apply]
      exact hstd b c (by have := c.isLt; omega)
    rw [h1]
    exact one_mem _
  | succ n ih =>
    intro k hk M hMI hinvM hstd
    obtain ⟨M', hM'I, hM'M⟩ := hinvM
    obtain ⟨j, hjk⟩ : ∃ j : Fin r, j.val = k := ⟨⟨k, by omega⟩, rfl⟩

    have hM'j : ∀ c : Fin r, c.val < k → M' j c = 0 := by
      intro c hc
      have h1 := congrFun (congrFun hM'M j) c
      have hcol : ∀ x, M x c = if x = c then 1 else 0 := fun x => hstd x c hc
      simp only [Matrix.mul_apply, hcol, mul_ite, mul_one, mul_zero] at h1
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h1
      rw [h1, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    have hsum : ∑ a ∈ Finset.univ.filter (fun a : Fin r => k ≤ a.val), M' j a * M a j = 1 := by
      have h1 := congrFun (congrFun hM'M j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h1
      split_ifs with ha
      · rfl
      · rw [hM'j a (by omega), zero_mul]
    obtain ⟨a, ha, y, hyO, hay⟩ := hL r _ (fun a => M' j a) (fun a => M a j)
      (fun a => hM'I j a) (fun a => hMI a j) hsum
    have hay' : M a j * y = 1 := hay
    have hka : k ≤ a.val := (Finset.mem_filter.mp ha).2

    obtain ⟨c₁, hc₁⟩ : ∃ c : ℂ, c = (1 - M j j) * y := ⟨_, rfl⟩
    have hc₁O : c₁ ∈ O := by rw [hc₁]; exact O.mul_mem (O.sub_mem O.one_mem (hMI j j)) hyO
    obtain ⟨d₁, hd₁⟩ : ∃ d : ℂ, d = if a = j then M j j - 1 else -c₁ := ⟨_, rfl⟩
    have hd₁O : d₁ ∈ O := by
      rw [hd₁]; split_ifs
      · exact O.sub_mem (hMI j j) O.one_mem
      · exact O.neg_mem hc₁O
    have hG₁ : (1 + Matrix.single j a d₁) * (1 + Matrix.single j a c₁) = 1 := by
      apply one_add_single_mul_one_add_single_eq_one
      rw [hd₁]
      split_ifs with haj
      · rw [haj] at hay'
        rw [hc₁]
        linear_combination (1 - M j j) * hay'
      · ring
    have hR₁I : bwD_Int O (1 + Matrix.single j a c₁) := bwD_Int_add bwD_Int_one (bwD_Int_single j a hc₁O)
    have hG₁I : bwD_Int O (1 + Matrix.single j a d₁) := bwD_Int_add bwD_Int_one (bwD_Int_single j a hd₁O)
    have hG₁E : 1 + Matrix.single j a d₁ ∈ bwA_EO O r := bwD_gen_mem j a hd₁O
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : Matrix (Fin r) (Fin r) ℂ, M₁ = (1 + Matrix.single j a c₁) * M := ⟨_, rfl⟩
    have hM₁e : ∀ x z, M₁ x z = M x z + if x = j then c₁ * M a z else 0 := by
      intro x z
      rw [hM₁, add_mul, one_mul, Matrix.add_apply, bwD_single_mul_apply]
    have hM₁I : bwD_Int O M₁ := by rw [hM₁]; exact bwD_Int_mul hR₁I hMI
    have hM₁jj : M₁ j j = 1 := by
      rw [hM₁e, if_pos rfl, hc₁]
      linear_combination (1 - M j j) * hay'
    have hMa : ∀ c : Fin r, c.val < k → M a c = 0 := by
      intro c hc
      rw [hstd a c hc, if_neg (Fin.ne_of_val_ne (by omega))]
    have hM₁c : ∀ x (c : Fin r), c.val < k → M₁ x c = if x = c then 1 else 0 := by
      intro x c hc
      rw [hM₁e, hMa c hc, mul_zero, ite_self, add_zero, hstd x c hc]

    obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin r) (Fin r) ℂ,
        S = ∑ b ∈ Finset.univ.erase j, Matrix.single b j (M₁ b j) := ⟨_, rfl⟩
    have hX0 : ∀ b ∈ Finset.univ.erase j, ∀ b' ∈ Finset.univ.erase j,
        Matrix.single b j (M₁ b j) * Matrix.single b' j (M₁ b' j) = 0 := by
      intro b _ b' hb'
      have hb'j : b' ≠ j := Finset.ne_of_mem_erase hb'
      ext x z
      rw [bwD_single_mul_apply, Matrix.zero_apply]
      simp [Matrix.single_apply, hb'j]
    have hSS : S * S = 0 := by
      rw [hS, Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun b' hb' => hX0 b hb b' hb'
    have hG₂E : 1 + S ∈ bwA_EO O r := by
      rw [hS]
      exact bwD_sum_mem _ (fun b => Matrix.single b j (M₁ b j)) (fun b _ => bwD_gen_mem b j (hM₁I b j)) hX0
    have hSI : bwD_Int O S := by
      rw [hS]; exact bwD_Int_sum _ _ fun b _ => bwD_Int_single b j (hM₁I b j)
    have hG₂ : (1 + S) * (1 - S) = 1 := by
      rw [add_mul, one_mul, mul_sub, mul_one, hSS, sub_zero, sub_add_cancel]
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : Matrix (Fin r) (Fin r) ℂ, M₂ = (1 - S) * M₁ := ⟨_, rfl⟩
    have hM₂e : ∀ x z, M₂ x z = M₁ x z - if x ∈ Finset.univ.erase j then M₁ x j * M₁ j z else 0 := by
      intro x z
      rw [hM₂, sub_mul, one_mul, Matrix.sub_apply, hS, Finset.sum_mul, Matrix.sum_apply]
      simp only [bwD_single_mul_apply]
      rw [Finset.sum_ite_eq]
    have hM₂I : bwD_Int O M₂ := by
      rw [hM₂]; exact bwD_Int_mul (bwD_Int_sub bwD_Int_one hSI) hM₁I
    have hstd₂ : ∀ x c : Fin r, c.val < k + 1 → M₂ x c = if x = c then 1 else 0 := by
      intro x c hc
      rw [hM₂e]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
      · rw [hM₁c j c hc, if_neg (Fin.ne_of_val_ne (by omega)), mul_zero, ite_self, sub_zero,
          hM₁c x c hc]
      · have hcj : c = j := Fin.ext (by omega)
        rw [hcj, hM₁jj, mul_one]
        by_cases hx : x = j
        · rw [hx]; simp [hM₁jj]
        · rw [if_pos (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩), sub_self, if_neg hx]
    have hM₂inv : ∃ M'', bwD_Int O M'' ∧ M'' * M₂ = 1 := by
      refine ⟨M' * (1 + Matrix.single j a d₁) * (1 + S),
        bwD_Int_mul (bwD_Int_mul hM'I hG₁I) (bwD_Int_add bwD_Int_one hSI), ?_⟩
      rw [hM₂, hM₁]
      calc M' * (1 + Matrix.single j a d₁) * (1 + S) * ((1 - S) * ((1 + Matrix.single j a c₁) * M))
          = M' * ((1 + Matrix.single j a d₁) * (((1 + S) * (1 - S)) * ((1 + Matrix.single j a c₁) * M))) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hG₂, Matrix.one_mul, ← Matrix.mul_assoc (1 + Matrix.single j a d₁), hG₁, Matrix.one_mul, hM'M]
    have hM₂E := ih (k + 1) (by omega) M₂ hM₂I hM₂inv hstd₂
    have hMeq : M = (1 + Matrix.single j a d₁) * ((1 + S) * M₂) := by
      rw [hM₂, ← Matrix.mul_assoc (1 + S), hG₂, Matrix.one_mul, hM₁, ← Matrix.mul_assoc, hG₁, Matrix.one_mul]
    rw [hMeq]
    exact mul_mem hG₁E (mul_mem hG₂E hM₂E)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
