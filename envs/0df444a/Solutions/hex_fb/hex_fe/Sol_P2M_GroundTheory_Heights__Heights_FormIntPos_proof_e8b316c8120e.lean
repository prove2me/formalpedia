-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FormIntPos_proof_e8b316c8120e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:11:07.891442+00:00
-- url     : https://prove2.me/submissions/0932b9f6-b8a4-4b9e-8e0d-0ee2bfedeb11

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Theorems.hex_b4.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7d.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_contDiffOn_fsLogReg_1721299e7b32
import Theorems.hex_18.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_mono_0dfd31dabb74
import Theorems.hex_a0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_smul_28823a5d6dcc
import Theorems.hex_80.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_measurable_fsLogReg_19b65a2a6887
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_28.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_abs_chartDens_le_2f3f1c71cee6
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open FormIntegralPositivity
namespace GroundTheory.Heights₂.Heights
namespace FormIntPos
theorem _root_.solution (hC : ConeToProjective.Statement) (hM : SliceFormMass.Statement)
    (hD : SheetLogNormDens.Statement) : FormIntPos.Statement := by
  intro n e h W u u' ε δ δ' hW hF hε hδ hδδ'
  obtain ⟨F, hF⟩ := hF
  obtain ⟨j, hj⟩ := hW.isRelevant
  have hℓ : ∃ ℓ : Fin n → ℂ, linForm ℓ ∉ W := ⟨Pi.single j 1, by rwa [linForm_single]⟩
  have hℓW : linForm hℓ.choose ∉ W := hℓ.choose_spec
  have hδ' : 0 < δ' := hδ.trans_le hδδ'
  have hform : ∀ a b, formInt h W e a b = varInt (W ⊔ Ideal.span {linForm hℓ.choose - 1}) (e + 1) a
      (vecCons b fun _ x => Real.log (h.dualNorm x)) := by
    intro a b
    rw [formInt, dif_pos hℓ]
  have hcone : ∀ δ₀, 0 < δ₀ → coneIntegral h W (e + 1) (fsLogReg h u δ₀) =
      varInt (W ⊔ Ideal.span {linForm hℓ.choose - 1}) (e + 1) (fsLogReg h u δ₀)
        (fun _ x => Real.log (h.dualNorm x)) := fun δ₀ hδ₀ =>
    hC n (e + 1) h W F hℓ.choose (fsLogReg h u δ₀) hW hF hℓW
      (fun t x ht => FubiniStudyLogRegularization.fsLogReg_smul h u δ₀ ht x)
      (FubiniStudyLogRegularization.contDiffOn_fsLogReg h u hδ₀).continuousOn
  rw [hform, hform, hcone δ hδ, hcone δ' hδ']
  unfold varInt
  split_ifs with hA
  swap
  · simp
  have hAfin := hA.choose_spec
  unfold chartInt

  have hint : ∀ δ₀, 0 < δ₀ → ∀ (c : Fin (e + 1) → ℝ) (ψ : Fin (e + 1) → (Fin n → ℂ) → ℝ),
      (∀ k (t : ℂ) x, t ≠ 0 → ψ k (t • x) = ψ k x) → (∀ k, ContDiffOn ℝ ∞ (ψ k) {x | x ≠ 0}) →
      Integrable (chartDens (W ⊔ Ideal.span {linForm hℓ.choose - 1}) hA.choose (fsLogReg h u δ₀)
        fun k x => c k * Real.log (h.dualNorm x) + ψ k x) := by
    intro δ₀ hδ₀ c ψ hψ hψs
    refine Integrable.mono' (hM n e h W F hℓ.choose hA.choose (fsLogReg h u δ₀) c ψ hW hF hℓW hAfin
      (fun t x ht => FubiniStudyLogRegularization.fsLogReg_smul h u δ₀ ht x)
      (FubiniStudyLogRegularization.contDiffOn_fsLogReg h u hδ₀).continuousOn hψ hψs) ?_
      (Eventually.of_forall fun y => ?_)
    · exact (SheetSumMeasurable.measurable_sheetSum hAfin (fun a b => a * b)
        (continuous_fst.mul continuous_snd).measurable (FubiniStudyLogRegularization.measurable_fsLogReg h u δ₀)
        _).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_chartDens_le _ _ _ _ y
  have h1 : ∀ δ₀, 0 < δ₀ → Integrable (chartDens (W ⊔ Ideal.span {linForm hℓ.choose - 1}) hA.choose
      (fsLogReg h u δ₀) (vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x))) := by
    intro δ₀ hδ₀
    have e1 : (fun (k : Fin (e + 1)) x => (vecCons 0 fun _ => 1 : Fin (e + 1) → ℝ) k *
        Real.log (h.dualNorm x) + (vecCons (fsLogReg h u' ε) fun _ _ => 0 :
          Fin (e + 1) → (Fin n → ℂ) → ℝ) k x) =
        vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x) := by
      funext k x
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
    rw [← e1]
    refine hint δ₀ hδ₀ _ _ (fun k t x ht => ?_) fun k => ?_
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact FubiniStudyLogRegularization.fsLogReg_smul h u' ε ht x
      · rfl
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact FubiniStudyLogRegularization.contDiffOn_fsLogReg h u' hε
      · exact contDiffOn_const
  have h2 : ∀ δ₀, 0 < δ₀ → Integrable (chartDens (W ⊔ Ideal.span {linForm hℓ.choose - 1}) hA.choose
      (fsLogReg h u δ₀) fun _ x => Real.log (h.dualNorm x)) := by
    intro δ₀ hδ₀
    have := hint δ₀ hδ₀ (fun _ => 1) (fun _ _ => 0) (fun _ _ _ _ => rfl) fun _ => contDiffOn_const
    simpa using this
  rw [← integral_add (h1 δ hδ) (h2 δ hδ), ← integral_add (h1 δ' hδ') (h2 δ' hδ')]
  refine integral_mono ((h1 δ hδ).add (h2 δ hδ)) ((h1 δ' hδ').add (h2 δ' hδ')) fun y => ?_

  have hfin := IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hAfin y
  simp only [chartDens, sheetSum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨hxZ, rfl⟩ := hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hxZ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simp [linForm] at this
  split_ifs with hs
  · have hpos := dens_sum_nonneg hD h u' hε hs.choose_spec hx0
    have hmono := mul_le_mul_of_nonneg_right (FubiniStudyLogRegularization.fsLogReg_mono h u hδ hδδ' x) hpos
    linarith
  · simp
end FormIntPos
end GroundTheory.Heights₂.Heights
