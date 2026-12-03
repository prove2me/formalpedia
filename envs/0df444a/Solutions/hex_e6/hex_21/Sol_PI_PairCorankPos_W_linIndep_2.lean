-- Prove2me | solution 2 for PI.PairCorankPos.W.linIndep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:05:55.852157+00:00
-- url     : https://prove2.me/submissions/bf45036f-05e9-4731-a2ef-2a8722e39cea

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_a5.hex_42.Thm_PI_PairCorankPos_W_gram_fvec
import Theorems.hex_dd.hex_60.Thm_PI_PairCorankPos_W_det_mul_last
import Theorems.hex_75.hex_ee.Thm_PI_PairCorankPos_W_eq_zero_of_mulVec
import Theorems.hex_6e.hex_85.Thm_PI_PairCorankPos_W_Dl_top
import Theorems.hex_b9.hex_b8.Thm_PI_PairCorankPos_W_Dl_r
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



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution {S : HSpace E} {r : ℕ} {T T' : E} (F : FlagG S r T) (F' : FlagG S r T')
    (hG : Gflag F F' ≠ 0) : LinearIndependent E (Sum.elim F.fvec F'.fvec) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set a : Fin (r + 1) → E := fun i => g (Sum.inl i) with ha_def
  set b : Fin (r + 1) → E := fun i => g (Sum.inr i) with hb_def
  have hsum : ∑ i, a i • F.fvec i + ∑ j, b j • F'.fvec j = 0 := by
    rw [Fintype.sum_sum_type] at hg
    simpa using hg
  set Z := Zhat F F' with hZ

  have hZb : ∀ c, (Z *ᵥ b) c = if c = Fin.last r then T * a (Fin.last r) else 0 := by
    intro c
    have h0 := congrArg (S.hT (F.fvec c)) hsum
    simp only [map_add, map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply, map_zero,
      smul_eq_mul, gram_fvec] at h0
    have e1 : ∑ i, a i * (if c = Fin.last r ∧ i = Fin.last r then -T else 0) =
        if c = Fin.last r then -T * a (Fin.last r) else 0 := by
      by_cases hc : c = Fin.last r
      · simp [hc, mul_comm]
      · simp [hc]
    have e2 : ∑ j, b j * S.hT (F.fvec c) (F'.fvec j) = (Z *ᵥ b) c := by
      simp only [Matrix.mulVec, dotProduct, hZ, Zhat, brS]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e1, e2] at h0
    by_cases hc : c = Fin.last r
    · simp only [hc, if_true] at h0 ⊢
      linear_combination h0
    · simp only [hc, if_false] at h0 ⊢
      linear_combination h0

  have hZa : ∀ d, (Z.conjTranspose *ᵥ a) d = if d = Fin.last r then T' * b (Fin.last r) else 0 := by
    intro d
    have h0 := congrArg (S.hT (F'.fvec d)) hsum
    simp only [map_add, map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply, map_zero,
      smul_eq_mul, gram_fvec] at h0
    have e1 : ∑ j, b j * (if d = Fin.last r ∧ j = Fin.last r then -T' else 0) =
        if d = Fin.last r then -T' * b (Fin.last r) else 0 := by
      by_cases hd : d = Fin.last r
      · simp [hd, mul_comm]
      · simp [hd]
    have e2 : ∑ i, a i * S.hT (F'.fvec d) (F.fvec i) = (Z.conjTranspose *ᵥ a) d := by
      simp only [Matrix.mulVec, dotProduct, hZ, Zhat, brS, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT_swap S (F.fvec i) (F'.fvec d), mul_comm]
    rw [e1, e2] at h0
    by_cases hd : d = Fin.last r
    · simp only [hd, if_true] at h0 ⊢
      linear_combination h0
    · simp only [hd, if_false] at h0 ⊢
      linear_combination h0
  set D := Z.det with hD
  set Dr := (Z.submatrix Fin.castSucc Fin.castSucc).det with hDr
  have hGe : Gflag F F' = D * star D - T * T' * (Dr * star Dr) := by
    simp only [Gflag, Dl_top, Dl_r, hD, hDr, hZ]
  rw [hGe] at hG
  have c1 : D * b (Fin.last r) = Dr * (T * a (Fin.last r)) := det_mul_last Z b _ hZb
  have c2 : star D * a (Fin.last r) = star Dr * (T' * b (Fin.last r)) := by
    have := det_mul_last Z.conjTranspose a _ hZa
    rwa [Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix,
      Matrix.det_conjTranspose] at this

  have hlast : a (Fin.last r) = 0 ∧ b (Fin.last r) = 0 := by
    by_contra hne
    apply hG
    by_cases ha : a (Fin.last r) = 0
    · have hb : b (Fin.last r) ≠ 0 := fun hb => hne ⟨ha, hb⟩
      rw [ha, mul_zero, mul_zero] at c1
      rw [ha, mul_zero] at c2
      have hD0 : D = 0 := (mul_eq_zero.1 c1).resolve_right hb
      have h3 : star Dr * T' = 0 := by
        have : star Dr * T' * b (Fin.last r) = 0 := by linear_combination -c2
        exact (mul_eq_zero.1 this).resolve_right hb
      linear_combination (star D) * hD0 - (T * Dr) * h3
    · by_cases hb : b (Fin.last r) = 0
      · rw [hb, mul_zero] at c1
        rw [hb, mul_zero, mul_zero] at c2
        have hsD : star D = 0 := (mul_eq_zero.1 c2).resolve_right ha
        have h3 : Dr * T = 0 := by
          have : Dr * T * a (Fin.last r) = 0 := by linear_combination -c1
          exact (mul_eq_zero.1 this).resolve_right ha
        linear_combination D * hsD - (T' * star Dr) * h3
      · have : a (Fin.last r) * b (Fin.last r) * (D * star D - T * T' * (Dr * star Dr)) = 0 := by
          linear_combination (star D * a (Fin.last r)) * c1 + (Dr * T * a (Fin.last r)) * c2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (mul_ne_zero ha hb)
        · exact h

  have hZb0 : Z *ᵥ b = 0 := by
    funext c; rw [hZb c, hlast.1, mul_zero]; simp
  have hb0 : b = 0 := by
    by_cases hD0 : D = 0
    · have hDr0 : Dr ≠ 0 := by
        intro h; apply hG; rw [hD0, h]; ring
      have hsub : (Z.submatrix Fin.castSucc Fin.castSucc) *ᵥ (fun i => b (Fin.castSucc i)) = 0 := by
        funext i
        have := congrFun hZb0 (Fin.castSucc i)
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast.2, mul_zero, add_zero,
          Pi.zero_apply] at this
        simpa [Matrix.mulVec, dotProduct] using this
      have h' := eq_zero_of_mulVec _ _ hDr0 hsub
      funext i
      induction i using Fin.lastCases with
      | last => exact hlast.2
      | cast j => exact congrFun h' j
    · exact eq_zero_of_mulVec Z b hD0 hZb0

  have hsumA : ∑ i : Fin r, a (Fin.castSucc i) • F.e i = 0 := by
    have h1 := hsum
    rw [hb0] at h1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Fin.sum_univ_castSucc,
      hlast.1, FlagG.fvec, Fin.snoc_castSucc, Fin.snoc_last] at h1
    simpa using h1
  have hA : ∀ i : Fin r, a (Fin.castSucc i) = 0 :=
    Fintype.linearIndependent_iff.1 F.e_indep _ hsumA
  rintro (i | j)
  · show a i = 0
    induction i using Fin.lastCases with
    | last => exact hlast.1
    | cast j => exact hA j
  · show b j = 0
    rw [hb0]; rfl
end PI.PairCorankPos.W
