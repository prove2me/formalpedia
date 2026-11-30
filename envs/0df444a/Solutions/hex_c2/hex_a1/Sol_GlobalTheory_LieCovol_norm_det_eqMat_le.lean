-- Prove2me | solution 1 for GlobalTheory.LieCovol.norm_det_eqMat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:19:10.925931+00:00
-- url     : https://prove2.me/submissions/47979b47-3c39-4154-98fb-5e094a5a1a3e

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
section Cell
variable {Z U : Matrix (Fin N) (Fin N) K} {R : Finset (Fin N × Fin N)}
private theorem two_mul_card_le_sq_of_forall_fst_lt_snd {N : ℕ} (T : Finset (Fin N × Fin N)) (hT : ∀ q ∈ T, q.1 < q.2) :
    2 * T.card ≤ N ^ 2 := by
  have hdisj : Disjoint T (T.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq'
    exact absurd ((hT _ hp).trans (hT _ hq)) (lt_irrefl _)
  have hc : (T.image Prod.swap).card = T.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have h := Finset.card_le_univ (T ∪ T.image Prod.swap)
  rw [Finset.card_union_of_disjoint hdisj, hc, Fintype.card_prod, Fintype.card_fin] at h
  rw [sq, two_mul]
  exact h
private theorem factorial_sq_le_pow_self_of_two_mul_le (c m : ℕ) (h : 2 * c ≤ m) : c.factorial ^ 2 ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simpa using Nat.one_le_pow m m hm
  · calc c.factorial ^ 2 ≤ (c ^ c) ^ 2 := Nat.pow_le_pow_left (Nat.factorial_le_pow c) 2
      _ = c ^ (2 * c) := by ring
      _ ≤ m ^ (2 * c) := Nat.pow_le_pow_left (by omega) _
      _ ≤ m ^ m := Nat.pow_le_pow_right (by omega) h
end Cell
end GlobalTheory.LieCovol
end
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LieCovol
theorem _root_.solution (φ : K →+* ℂ) (Z : Matrix (Fin N) (Fin N) K) (b : ℝ)
    (hb : ∀ (t : ℕ) (I J : Fin t → Fin N), ‖φ ((Z.submatrix I J).det)‖ ≤ b) (T : Finset (Fin N × Fin N))
    (hT : ∀ q ∈ T, q.1 < q.2) (e : T → {q : Fin N × Fin N // q.1 ≤ q.2}) :
    ‖φ ((eqMat Z T).submatrix e id).det‖ ^ 2 ≤ (4 * (N : ℝ) ^ 2 * max 1 b ^ 4) ^ N ^ 2 := by
  have hb1 : 1 ≤ b := by simpa using hb 0 Fin.elim0 Fin.elim0
  rw [max_eq_right hb1]
  have hZ : ∀ i j, ‖φ (Z i j)‖ ≤ b := fun i j => by
    simpa [Matrix.det_unique] using hb 1 (fun _ => i) (fun _ => j)
  have hA : ∀ i j, ‖φ (Z.adjugate i j)‖ ≤ b := by
    intro i j
    cases N with
    | zero => exact i.elim0
    | succ n =>
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, map_mul, norm_mul, map_pow, map_neg, map_one,
        norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact hb n _ _
  have hent : ∀ i j, NormedField.toAbsoluteValue ℂ
      ((φ.mapMatrix ((eqMat Z T).submatrix e id)) i j) ≤ b ^ 2 := by
    intro i j
    show ‖φ (Z _ _ * Z.adjugate _ _)‖ ≤ b ^ 2
    rw [map_mul, norm_mul, sq]
    exact mul_le_mul (hZ _ _) (hA _ _) (norm_nonneg _) (by linarith)
  have hdet := Matrix.det_le hent
  rw [← RingHom.map_det, Fintype.card_coe, nsmul_eq_mul] at hdet
  have hx : ‖φ ((eqMat Z T).submatrix e id).det‖ ≤ (T.card.factorial : ℝ) * (b ^ 2) ^ T.card := hdet
  have hc := two_mul_card_le_sq_of_forall_fst_lt_snd T hT
  have hfac : ((T.card.factorial : ℝ)) ^ 2 ≤ ((N : ℝ) ^ 2) ^ (N ^ 2) := by
    exact_mod_cast factorial_sq_le_pow_self_of_two_mul_le T.card (N ^ 2) hc
  calc ‖φ ((eqMat Z T).submatrix e id).det‖ ^ 2
        ≤ ((T.card.factorial : ℝ) * (b ^ 2) ^ T.card) ^ 2 := by gcongr
      _ = ((T.card.factorial : ℝ)) ^ 2 * b ^ (4 * T.card) := by ring
      _ ≤ ((N : ℝ) ^ 2) ^ (N ^ 2) * b ^ (4 * N ^ 2) := by
        exact mul_le_mul hfac (pow_le_pow_right₀ hb1 (by linarith)) (by positivity) (by positivity)
      _ ≤ (4 * (N : ℝ) ^ 2 * b ^ 4) ^ (N ^ 2) := by
        have h4 : (4 * (N : ℝ) ^ 2 * b ^ 4) ^ (N ^ 2) = 4 ^ (N ^ 2) * (((N : ℝ) ^ 2) ^ (N ^ 2) * b ^ (4 * N ^ 2)) := by
          rw [mul_pow, mul_pow, pow_mul b 4]
          ring
        rw [h4]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))
end GlobalTheory.LieCovol
