-- Prove2me | solution 1 for GlobalTheory.Amp.CommonStab.range_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:48:42.060431+00:00
-- url     : https://prove2.me/submissions/53859af3-9771-47a4-a11c-19fbaf0517f4

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagZeroMiddleInverseMinorOrthogonalStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorphStatement
import Definitions.hex_7e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismPropertiesStatement
import Definitions.hex_50.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructureStatement
import Definitions.hex_69.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalForm
import Theorems.hex_e1.hex_13.Thm_GlobalTheory_Amp_CommonStab_mv
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_Amp_CommonStab_bv
import Theorems.hex_58.hex_f6.Thm_GlobalTheory_Amp_CommonStab_bv_ne
import Theorems.hex_f5.hex_29.Thm_GlobalTheory_Amp_CommonStab_van_map
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_Amp_CommonStab_nf
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_Amp_CommonStab_upper_tri
import Theorems.hex_5a.hex_36.Thm_GlobalTheory_Amp_CommonStab_upper_diag
import Theorems.hex_c6.hex_ca.Thm_GlobalTheory_Amp_CommonStab_upper_unit
import Theorems.hex_c8.hex_a8.Thm_GlobalTheory_Amp_CommonStab_inv_tri
import Theorems.hex_cf.hex_be.Thm_GlobalTheory_Amp_CommonStab_inv_diag
import Theorems.hex_99.hex_b7.Thm_GlobalTheory_Amp_CommonStab_upperIn_tri
import Theorems.hex_e8.hex_88.Thm_GlobalTheory_Amp_CommonStab_col_es
import Theorems.hex_5c.hex_cb.Thm_GlobalTheory_Amp_CommonStab_herm_zero_left
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_Amp_CommonStab_herm_zero_right
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_f3.hex_e9.Thm_GlobalTheory_T_isotropicLeviEmbedding_homomorphism_properties
import Theorems.hex_e5.hex_57.Thm_GlobalTheory_T_isotropicStabilizerRadical_structure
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.CommonStab
variable {k r j : ℕ}
namespace GlobalTheory.Amp.CommonStab
theorem _root_.solution {hj : j ≤ r} {β : Fin r → ℕ} {c c' : ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
    (hg : IsUnit g.det) (h0 : IsNormal0 k r hj β c' z' z g) (h : IsNormal0 k r hj β c z z' g⁻¹)
    (hW : ∀ w, inWb k r w → inWb k r (g⁻¹ *ᵥ w)) (hcc : c * c' = 1) :
    Set.range (rEl k r j β) ⊆ Rset k r g := by
  rintro _ ⟨⟨x, q⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, upperIn β x = upper y := ⟨_, rfl⟩
  obtain ⟨B, s, t, hp, hB, hS⟩ : ∃ B s t, pTop k r j q = pEl k r B (skewM s t) ∧ (∀ a : Fin r, a.val < j → B a = 0) ∧
      ∀ a b : Fin r, b.val < j → skewM s t a b = 0 := by
    refine ⟨_, _, _, rfl, fun a ha => dif_neg (by omega), fun a b hb => ?_⟩
    unfold skewM
    split_ifs with h1 h2
    · exact dif_neg (by rw [Fin.lt_def] at h1; simp only; omega)
    · dsimp only
      rw [dif_neg (by omega)]; simp
    · have : a = b := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      subst this
      simp only
      rw [dif_neg (by omega)]; simp
  have hblk : (upper y).BlockTriangular (OrderDual.toDual ∘ β) := hy ▸ upperIn_tri β x
  have hρ : rEl k r j β (x, q) = uEmb k r (upper y) * pEl k r B (skewM s t) := by
    unfold rEl; rw [← hy, ← hp]
  rw [hρ]
  have hu := upper_unit y
  have hmon : Monotone β := h.2.2.2.1
  have hlast := h.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := nf h
  obtain ⟨-, -, u1, -, u3⟩ := (GlobalTheory.T.isotropicLeviEmbedding_homomorphism_properties k r).2.2.1 _ hu
  obtain ⟨p1, -, -, p4⟩ := (GlobalTheory.T.isotropicStabilizerRadical_structure k r).1 B (skewM s t)
  have hN : uEmb k r (upper y) * pEl k r B (skewM s t) ∈ Nset k r :=
    (nSubgroup k r).2.1 _ ((GlobalTheory.T.isotropicLeviEmbedding_homomorphism_properties k r).2.2.2 y).2 _ (p4 ((GlobalTheory.T.isotropicStabilizerRadical_structure k r).2.1 s t)).1
  obtain ⟨-, g2, -⟩ := uHGroup _ (Hpk k r) (by
    have := congrArg Matrix.det (hpkFacts k r).2.1
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this)
  have hgg : ∀ v, g *ᵥ (g⁻¹ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg, Matrix.one_mulVec]
  have hges : ∀ a b : Fin r, a.val < j → b.val < j → g⁻¹ (esI k r b) (eI k r a) ≠ 0 → ∀ i,
      g⁻¹ (esI k r b) (eI k r a) * g i (esI k r b) = bvec (eI k r a) i := fun a b ha hb hY i => by
    have := congrFun (hgg (bvec (eI k r a))) i
    rwa [(h3 a b ha hb hY).2, Matrix.mulVec_smul, Pi.smul_apply, mv, smul_eq_mul] at this
  have hutop : ∀ a b : Fin r, a.val < j → j ≤ b.val → upper y a b = 0 := fun a b ha hb =>
    hblk (show β a < β b from lt_of_le_of_ne (hmon (by rw [Fin.le_def]; omega))
      fun he => by have := (hlast a b hb).1 he; omega)
  refine ⟨hN, g2 _ (g2 _ h0.1 _ hN.1) _ h.1, fun a i hi => ?_, fun i p hp1 hp2 hi => ?_⟩
  · rw [← mv (g * _ * _), ← bv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    by_cases ha : a.val < j
    · obtain ⟨b, hb, hY⟩ := h2 a ha
      rw [(h3 a b ha hb hY).2, Matrix.mulVec_smul, col_es hu, hB b hb]
      simp only [hS _ b hb, herm_zero_left, Pi.zero_apply, zero_smul, zero_div, sub_zero, Finset.sum_const_zero,
        add_zero, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply, Finset.sum_apply, mv, smul_eq_mul]
      rw [Finset.sum_eq_single b, inv_diag, star_one, one_mul, hges a b ha hb hY]
      · intro b' _ hb'
        by_cases hz : (upper y)⁻¹ b b' = 0
        · rw [hz, star_zero, zero_mul]
        have e1 : b < b' := lt_of_le_of_ne (not_lt.1 fun hlt => hz (inv_tri hu (upper_tri y) hlt)) hb'.symm
        have e2 : β b = β b' := le_antisymm (hmon e1.le) (not_lt.1 fun hlt => hz (inv_tri hu hblk hlt))
        have e3 : b'.val < j := by
          by_contra hc
          have := (hlast b b' (by omega)).1 e2
          omega
        obtain ⟨a', ha', hY'⟩ := h1 b' e3
        have e4 := h4 a b a' b' ha hb ha' e3 hY hY' e2 e1
        have e5 := hges a' b' ha' e3 hY' i
        rw [bv_ne (by rintro rfl; simp only [eI] at hi; rw [Fin.lt_def] at e4; omega)] at e5
        rw [(mul_eq_zero.1 e5).resolve_left hY', mul_zero]
      · simp
    · rw [(h.2.2.2.2.2.2.1 a (by omega)).1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, p1, u1]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a, upper_diag, one_mul, (h0.2.2.2.2.2.2.1 a (by omega)).1, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, hcc, one_mul]
      · intro a' _ ha'
        by_cases e1 : a'.val < j
        · rw [hutop a' a e1 (by omega), zero_mul]
        rcases lt_or_gt_of_ne ha' with e2 | e2
        · rw [(h0.2.2.2.2.2.2.1 a' (by omega)).1, Pi.smul_apply,
            bv_ne (by rintro rfl; simp only [eI] at hi; rw [Fin.lt_def] at e2; omega), smul_zero, mul_zero]
        · rw [upper_tri y e2, zero_mul]
      · simp
  · rw [← mv (g * _ * _), ← bv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hw : inWb k r (g⁻¹ *ᵥ bvec p) := hW _ fun i' hi' => bv_ne (by rintro rfl; omega)
    have e0 : pEl k r B (skewM s t) *ᵥ (g⁻¹ *ᵥ bvec p) =
        g⁻¹ *ᵥ bvec p + (pEl k r B (skewM s t) - 1) *ᵥ (g⁻¹ *ᵥ bvec p) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [e0, Matrix.mulVec_add, u3 _ hw, Matrix.mulVec_add, hgg, Pi.add_apply, add_eq_left]
    refine van_map (P := fun i' => ¬ (j ≤ i'.val ∧ i'.val < r)) (Q := fun i' => r ≤ i'.val) _ _ ?_ ?_ i hi
    · intro i' p' hi' hp'
      have hp' := not_not.1 hp'
      have := congrFun (h0.2.2.2.2.2.2.1 ⟨p'.val, hp'.2⟩ hp'.1).1 i'
      rw [mv, Pi.smul_apply, bv_ne (by rintro rfl; simp only [eI] at hi'; omega), smul_zero] at this
      exact this
    refine van_map (P := fun i' => ¬ (j ≤ i'.val ∧ i'.val < r)) _ _ ?_ ?_
    · intro i' p' hi' hp'
      have hp' := not_not.1 hp'
      have := congrFun (u1 ⟨p'.val, hp'.2⟩) i'
      rw [mv, Finset.sum_apply, Finset.sum_eq_zero] at this
      · exact this
      · intro a _
        by_cases ha : a.val < j
        · rw [hutop a _ ha hp'.1, zero_smul]; rfl
        · rw [Pi.smul_apply, bv_ne (by rintro rfl; exact hi' ⟨by simp only [eI]; omega, a.2⟩), smul_zero]
    refine van_map (P := fun i' => i'.val < r ∨ r + k < i'.val) _ _ ?_ hw
    intro i' p' hi' hp'
    rw [Matrix.sub_apply, Matrix.one_apply]
    unfold pEl
    split_ifs with c1 c2 c3 c4
    · simp
    · rw [hB _ (by simp only; omega), herm_zero_right]; simp
    · omega
    · omega
    · simp
end GlobalTheory.Amp.CommonStab
