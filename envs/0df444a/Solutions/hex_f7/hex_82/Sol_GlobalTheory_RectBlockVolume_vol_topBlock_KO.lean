-- Prove2me | solution 1 for GlobalTheory.RectBlockVolume.vol_topBlock_KO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:30.892456+00:00
-- url     : https://prove2.me/submissions/39644297-9dfa-4776-ab69-6948ba019c5d

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
import Theorems.hex_25.hex_f1.Thm_GlobalTheory_RectBlockVolume_volM_rect_blocks
import Theorems.hex_4e.hex_50.Thm_GlobalTheory_RectBlockVolume_reidx_apply
import Theorems.hex_f3.hex_1a.Thm_GlobalTheory_RectBlockVolume_reidx_mp
import Theorems.hex_19.hex_13.Thm_GlobalTheory_RectBlockVolume_volKO_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_8b.Thm_GlobalTheory_BoxVolume_volM_box
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_IndexVolume_secondCountable
import Theorems.hex_da.hex_2a.Thm_GlobalTheory_ParahoricConjBlocks_mem_KO_val_iff
import Theorems.hex_46.hex_6c.Thm_GlobalTheory_ParahoricConjBlocks_val_lt_one_iff
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open ValuativeRel
namespace GlobalTheory.RectBlockVolume
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), ν.IsAddHaarMeasure → ∀ (a b r : ℕ), r ≤ a → r ≤ b → (GlobalTheory.SplitWeil.volM ν (Fin b) (Fin a) {x | topL r x ∈ Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)) ∧ (∀ i j, ValuativeRel.valuation k (x i j) ≤ 1) ∧ ∀ i j, r ≤ i.val → j.val < r → ValuativeRel.valuation k (x i j) < 1}).toReal = (GlobalTheory.SplitWeil.volM ν (Fin b) (Fin a) {x | ∀ i j, ValuativeRel.valuation k (x i j) ≤ 1}).toReal * ((∏ n ∈ Finset.Ioc 0 r, (1 - ((GlobalTheory.SplitWeil.resCard k : ℝ) ^ n)⁻¹)) * ((GlobalTheory.SplitWeil.resCard k : ℝ) ^ (r * (b - r)))⁻¹) := by
  intro k _ _ _ _ _ _ ν hν a b r hra hrb
  haveI := hν
  haveI := GlobalTheory.SplitWeil.secondCountable k
  haveI : SigmaFinite ν := inferInstance
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hra
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hrb
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : kˣ, valuation k (ϖ : k) = uniformizer k := by
    obtain ⟨x, hx⟩ := valuation_surjective (uniformizer k)
    refine ⟨Units.mk0 x fun h => ?_, hx⟩
    subst h
    rw [map_zero] at hx
    exact (show uniformizer k ≠ 0 by simp) hx.symm
  have hset : GlobalTheory.RectBlockVolume.reidx r a' b' ⁻¹' {x : Matrix (Fin (r + b')) (Fin (r + a')) k | topL r x ∈ Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)) ∧ (∀ i j, valuation k (x i j) ≤ 1) ∧ ∀ i j, r ≤ i.val → j.val < r → valuation k (x i j) < 1} =
      {y | y.toBlocks₁₁ ∈ Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)) ∧
        y.toBlocks₁₂ ∈ {z : Matrix (Fin r) (Fin a') k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (0 : ℤ)) i j))} ∧
        y.toBlocks₂₁ ∈ {z : Matrix (Fin b') (Fin r) k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (1 : ℤ)) i j))} ∧
        y.toBlocks₂₂ ∈ {z : Matrix (Fin b') (Fin a') k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (0 : ℤ)) i j))}} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have htop : topL r (GlobalTheory.RectBlockVolume.reidx r a' b' y) = y.toBlocks₁₁ := by
      ext i j
      simp only [topL]
      rw [dif_pos ⟨by omega, by omega⟩]
      have e1 : (⟨i.val, by omega⟩ : Fin (r + b')) = finSumFinEquiv (Sum.inl i) := Fin.ext (by simp)
      have e2 : (⟨j.val, by omega⟩ : Fin (r + a')) = finSumFinEquiv (Sum.inl j) := Fin.ext (by simp)
      rw [e1, e2, GlobalTheory.RectBlockVolume.reidx_apply]
      rfl
    rw [htop]
    have hall : ∀ P : Fin (r + b') → Fin (r + a') → Prop,
        (∀ i j, P i j) ↔ ∀ i j, P (finSumFinEquiv i) (finSumFinEquiv j) := fun P =>
      ⟨fun h i j => h _ _, fun h i j => by simpa using h (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)⟩
    rw [hall (fun i j => valuation k (GlobalTheory.RectBlockVolume.reidx r a' b' y i j) ≤ 1),
      hall (fun i j => r ≤ i.val → j.val < r → valuation k (GlobalTheory.RectBlockVolume.reidx r a' b' y i j) < 1)]
    have n1 : ∀ i : Fin r, ¬ r ≤ i.val := fun i => not_le.mpr i.2
    have n2 : ∀ j : Fin a', ¬ (r + j.val < r) := fun j => by omega
    simp only [GlobalTheory.RectBlockVolume.reidx_apply, Sum.forall, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.coe_castAdd, Fin.coe_natAdd, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply, zpow_zero,
      zpow_one, map_one, n1, n2, false_implies, implies_true, and_true, Nat.le_add_right, Fin.is_lt, true_implies,
      ← GlobalTheory.ParahoricConjBlocks.val_lt_one_iff hϖ]
    constructor
    · rintro ⟨hK, ⟨hI1, hI2⟩, -, hL⟩
      exact ⟨hK, fun i j => (hI1 i).2 j, hL, fun i j => (hI2 i).2 j⟩
    · rintro ⟨hK, h12, hL, h22⟩
      have hK' := (GlobalTheory.ParahoricConjBlocks.mem_KO_val_iff _).1 hK
      exact ⟨hK, ⟨fun i => ⟨fun j => hK'.1 i j, fun j => h12 i j⟩,
        fun i => ⟨fun j => (hL i j).le, fun j => h22 i j⟩⟩, trivial, hL⟩
  have hpre : GlobalTheory.SplitWeil.volM ν (Fin (r + b')) (Fin (r + a')) {x : Matrix (Fin (r + b')) (Fin (r + a')) k | topL r x ∈ Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)) ∧ (∀ i j, valuation k (x i j) ≤ 1) ∧ ∀ i j, r ≤ i.val → j.val < r → valuation k (x i j) < 1} =
      GlobalTheory.SplitWeil.volM ν (Fin r ⊕ Fin b') (Fin r ⊕ Fin a') {y | y.toBlocks₁₁ ∈ Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)) ∧
        y.toBlocks₁₂ ∈ {z : Matrix (Fin r) (Fin a') k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (0 : ℤ)) i j))} ∧
        y.toBlocks₂₁ ∈ {z : Matrix (Fin b') (Fin r) k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (1 : ℤ)) i j))} ∧
        y.toBlocks₂₂ ∈ {z : Matrix (Fin b') (Fin a') k | ∀ i j, valuation k (z i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (0 : ℤ)) i j))}} := by
    rw [← hset]
    exact ((GlobalTheory.RectBlockVolume.reidx_mp ν r a' b').measure_preimage_equiv _).symm
  have htot : GlobalTheory.SplitWeil.volM ν (Fin (r + b')) (Fin (r + a')) {x : Matrix (Fin (r + b')) (Fin (r + a')) k | ∀ i j, valuation k (x i j) ≤ 1} =
      GlobalTheory.SplitWeil.volM ν (Fin (r + b')) (Fin (r + a')) {y | ∀ i j, valuation k (y i j) ≤ valuation k ((ϖ : k) ^ ((fun _ _ => (0 : ℤ)) i j))} := by
    simp only [zpow_zero, map_one]
  rw [hpre, htot, GlobalTheory.RectBlockVolume.volM_rect_blocks, GlobalTheory.BoxVolume.volM_box k ν ϖ hϖ, GlobalTheory.BoxVolume.volM_box k ν ϖ hϖ,
    GlobalTheory.BoxVolume.volM_box k ν ϖ hϖ, GlobalTheory.BoxVolume.volM_box k ν ϖ hϖ]
  clear hset hpre htot
  have hq0 : (0 : ℝ) ≤ (GlobalTheory.SplitWeil.resCard k : ℝ) := Nat.cast_nonneg _
  simp only [Fintype.card_fin, Finset.sum_const_zero, neg_zero, zpow_zero, ENNReal.ofReal_one, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel_left]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (zpow_nonneg hq0 _), GlobalTheory.RectBlockVolume.volKO_real]
  have hz : ∀ m n : ℕ, (GlobalTheory.SplitWeil.resCard k : ℝ) ^ (-((m : ℤ) * (n : ℤ))) = ((GlobalTheory.SplitWeil.resCard k : ℝ) ^ (n * m))⁻¹ := by
    intro m n
    rw [_root_.zpow_neg, show ((m : ℤ) * (n : ℤ)) = ((n * m : ℕ) : ℤ) by push_cast; ring, _root_.zpow_natCast]
  rw [hz]
  ring
end GlobalTheory.RectBlockVolume
