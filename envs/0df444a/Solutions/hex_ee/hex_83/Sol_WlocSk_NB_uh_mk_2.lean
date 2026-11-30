-- Prove2me | solution 2 for WlocSk.NB.uh_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T14:18:16.398517+00:00
-- url     : https://prove2.me/submissions/804b09a9-cbe3-49d8-8676-8fb266e3f966

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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


attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ww
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_ss
section
open Matrix Formalism.QuantumDeterminants
noncomputable section
namespace WlocSk.NB
variable {k r : ℕ}
section mk
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
private theorem mkM_pos_lemma (p q : Ix k r) :
    mkM A B C E F (posE k r p) (posE k r q) = blk A B C E F p q := by
  simp only [mkM, Equiv.symm_apply_apply]
private theorem hpkE_lemma (a : Fin r) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inl a)) y = if y = posE k r (Sum.inr (Sum.inr a)) then 1 else 0 := by
  have v1 : ((posE k r (Sum.inl a) : Fin (2 * r + k + 1)) : ℕ) = a := rfl
  have v3 : ((posE k r (Sum.inr (Sum.inr a)) : Fin (2 * r + k + 1)) : ℕ) = 2 * r + k - a := rfl
  have ha := a.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v1, v3]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem hpkW_lemma_2 (c : Fin (k + 1)) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inr (Sum.inl c))) y =
      if y = posE k r (Sum.inr (Sum.inl c)) then (if c.val = k then -1 else 1) else 0 := by
  have v2 : ((posE k r (Sum.inr (Sum.inl c)) : Fin (2 * r + k + 1)) : ℕ) = r + c := rfl
  have hc := c.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v2]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem hpkS_lemma_3 (a : Fin r) (y : Fin (2 * r + k + 1)) :
    Hpk k r (posE k r (Sum.inr (Sum.inr a))) y = if y = posE k r (Sum.inl a) then 1 else 0 := by
  have v1 : ((posE k r (Sum.inl a) : Fin (2 * r + k + 1)) : ℕ) = a := rfl
  have v3 : ((posE k r (Sum.inr (Sum.inr a)) : Fin (2 * r + k + 1)) : ℕ) = 2 * r + k - a := rfl
  have ha := a.isLt
  have hy := y.isLt
  simp only [Hpk, Fin.ext_iff, v1, v3]
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem uhE_lemma_4 (g : Mx k r) (i j : Fin (2 * r + k + 1)) :
    (gᴴ * Hpk k r * g) i j =
      ∑ a : Fin r, star (g (posE k r (Sum.inl a)) i) * g (posE k r (Sum.inr (Sum.inr a))) j +
      (∑ c : Fin (k + 1), star (g (posE k r (Sum.inr (Sum.inl c))) i) *
          ((if c.val = k then -1 else 1) * g (posE k r (Sum.inr (Sum.inl c))) j) +
        ∑ a : Fin r, star (g (posE k r (Sum.inr (Sum.inr a))) i) * g (posE k r (Sum.inl a)) j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← (posE k r).sum_comp]
  simp only [Fintype.sum_sum_type, Matrix.conjTranspose_apply, Matrix.mul_apply, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end mk
end WlocSk.NB
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open WlocSk WlocSk.NB
variable {k r : ℕ}
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
namespace WlocSk.NB
theorem _root_.solution (h2 : Aᴴ * F = 1) (h3 : E = -(dD k * (Bᴴ * F)))
    (h4 : Fᴴ * C + (Fᴴ * C)ᴴ + Eᴴ * dD k * E = 0) : mkM A B C E F ∈ UH (Hpk k r) := by
  show (mkM A B C E F)ᴴ * Hpk k r * mkM A B C E F = Hpk k r
  have hs : ∀ (P : Prop) [Decidable P], star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    intro P _
    split_ifs <;> simp
  have hmz : ∀ (P : Prop) [Decidable P] (a b : ℂ), a * (if P then b else 0) = if P then a * b else 0 := by
    intro P _ a b
    split_ifs <;> simp
  have hDD : dD k * dD k = 1 := by
    unfold dD
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    by_cases h : j.val = k <;> simp [h]
  have hDh : (dD k)ᴴ = dD k := by
    unfold dD
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases h : j.val = k <;> simp [h]
  have hDE : ∀ j b, (dD k * E) j b = (if j.val = k then -1 else 1) * E j b := fun j b => by
    unfold dD
    exact Matrix.diagonal_mul _ _ _ _
  have hED : ∀ a j, (Eᴴ * dD k) a j = star (E j a) * (if j.val = k then -1 else 1) := fun a j => by
    unfold dD
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have h3' : Bᴴ * F + dD k * E = 0 := by
    rw [h3, Matrix.mul_neg, ← Matrix.mul_assoc, hDD, Matrix.one_mul, add_neg_cancel]
  have h2' : Fᴴ * A = 1 := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one] at this
  have e2 : ∀ a b, ∑ c, star (A c a) * F c b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun h2 a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.conjTranspose_apply] using this
  have e2' : ∀ a b, ∑ c, star (F c a) * A c b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun h2' a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa only [Matrix.conjTranspose_apply] using this
  have e3 : ∀ j b, ∑ c, star (B c j) * F c b + (if j.val = k then -1 else 1) * E j b = 0 := fun j b => by
    have := congrFun (congrFun h3' j) b
    rw [Matrix.add_apply, hDE, Matrix.mul_apply, Matrix.zero_apply] at this
    simpa only [Matrix.conjTranspose_apply] using this
  have h3'' : Fᴴ * B + Eᴴ * dD k = 0 := by
    have := congrArg Matrix.conjTranspose h3'
    rwa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hDh, Matrix.conjTranspose_zero] at this
  have e3' : ∀ a j, ∑ c, star (F c a) * B c j + star (E j a) * (if j.val = k then -1 else 1) = 0 :=
    fun a j => by
      have := congrFun (congrFun h3'' a) j
      rw [Matrix.add_apply, hED, Matrix.mul_apply, Matrix.zero_apply] at this
      simpa only [Matrix.conjTranspose_apply] using this
  have h4' : Cᴴ * F + Eᴴ * (dD k * E) + Fᴴ * C = 0 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Eᴴ] at h4
    rw [← h4]
    abel
  have e4 : ∀ a b, ∑ c, star (C c a) * F c b +
      (∑ j, star (E j a) * (if j.val = k then -1 else 1) * E j b + ∑ c, star (F c a) * C c b) = 0 :=
    fun a b => by
      have := congrFun (congrFun h4' a) b
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        Matrix.zero_apply] at this
      simp only [Matrix.conjTranspose_apply, hDE, ← mul_assoc] at this
      linear_combination this
  ext i j
  obtain ⟨p, rfl⟩ := (posE k r).surjective i
  obtain ⟨q, rfl⟩ := (posE k r).surjective j
  rw [uhE_lemma_4]
  simp only [mkM_pos_lemma]
  rcases p with a' | c' | a' <;> rcases q with b | c'' | b
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    all_goals
      rw [e2 a' b]
      by_cases h : a' = b
      · subst h; simp
      · simp [h, Ne.symm h]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    all_goals
      by_cases h : c' = c''
      · subst h; simp
      · simp [h, Ne.symm h]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    all_goals linear_combination e3 c' b
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    all_goals
      rw [e2' a' b]
      by_cases h : a' = b
      · subst h; simp
      · simp [h, Ne.symm h]
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, hmz]
    all_goals linear_combination e3' a' c''
  · simp only [blk, hpkE_lemma, hpkW_lemma_2, hpkS_lemma_3, (posE k r).apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hs, ← mul_assoc, boole_mul, mul_boole, ite_zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
    all_goals linear_combination e4 a' b
end WlocSk.NB
