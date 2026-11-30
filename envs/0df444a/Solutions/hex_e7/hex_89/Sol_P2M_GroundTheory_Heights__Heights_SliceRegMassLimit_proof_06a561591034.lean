-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_proof_06a561591034
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:44.784563+00:00
-- url     : https://prove2.me/submissions/a332e8a3-2fcf-4b98-b8a3-bdfccba10463

import Mathlib
import Definitions.hex_5a.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassLimit
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_86.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormLelongCompact
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_9d.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_3f.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceComponents
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_45.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongRegularise
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_61.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassLimit
import Theorems.hex_a2.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_sub_058d453dd023
import Theorems.hex_79.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceRegMassLimit_varInt_one_fsLogReg_45f0d9f2e9cd
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_08.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ChartHomogenise_proof_a08065262b6f
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_65.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_ChartLocalOrder_proof_c02df12483c9
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_9e.hex_42.Thm_P2M_GroundTheory_Heights__Heights_DehomogOrd_proof_95c60a838754
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_c3.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FormIntSymm_proof_9a40e923f73c
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_1f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LelongRegularise_proof_dfe9c2a6cf8c
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_97.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LocalMultOrd_proof_21316c672e2e
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_b8.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_SliceComponents_proof_b8a60b85d8c5
import Theorems.hex_0a.hex_22.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
import Theorems.hex_b2.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SliceMassFinite_proof_bc4c1f25045e
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_bb.hex_85.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_proof_5f0bc402ccc8
import Theorems.hex_9c.hex_58.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_ringKrullDim_of_isFiniteProjection_d64b99b5e2d4
import Theorems.hex_58.hex_59.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_fsLogReg_ea0641a814f1
import Theorems.hex_7b.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_fsLogReg_smul_17c74930b878
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ne_zero_of_mem_zeroSet_slice_195945c55013
import Theorems.hex_51.hex_23.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_slice_70443648dabb
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceRegMassLimit
theorem _root_.solution (hC : SliceCutOffLimit.Statement) (hS : StokesOnVariety.Statement)
    (hLC : SliceFormLelongCompact.Statement) (hSec : SliceSectionMass.Statement) (hM : SliceFormMass.Statement)
    (hCM : ChartMassCompact.Statement) : SliceRegMassLimit.Statement := by
  intro n e h W F u' ℓ f hW hF hu hℓ hℓP hf hfc
  obtain ⟨hJ, -, -⟩ := SliceIdeal.proof n (e + 1) W F ℓ hW hF hℓ
  obtain ⟨-, himg, -⟩ := SliceComponents.proof n W u' ℓ hW hℓP
  have hω := smoothNear_log_dualNorm_slice h W ℓ
  have hlinG : ∀ ε : ℝ, 0 < ε → varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun x => 1 - f x)
      (vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x)) =
      varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun _ => 1)
        (vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x)) -
      varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) f
        (vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x)) := by
    intro ε hε
    refine SliceRegMassLimit.varInt_one_sub hCM hJ (fun i => Fin.cases ?_ (fun _ => hω) i) hf hfc
      fun A hA => ?_
    · have := hM n e h W F ℓ A (fun _ => 1) (Fin.cons 0 fun _ => 1) (Fin.cons (fsLogReg h u' ε) fun _ _ => 0)
        hW hF hℓ hA (fun _ _ _ => rfl) continuousOn_const
        (fun k => Fin.cases (fsLogReg_smul h u' ε) (fun _ _ _ _ => rfl) k)
        (fun k => Fin.cases (contDiffOn_fsLogReg h u' hε) (fun _ => contDiffOn_const) k)
      convert this using 2
      funext k x
      refine Fin.cases ?_ (fun i => ?_) k <;> simp
    · exact ⟨{x | x ≠ 0}, isOpen_ne, fun x hx => ne_zero_of_mem_zeroSet_slice hx, contDiffOn_fsLogReg h u' hε⟩
  have hlinω : varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun x => 1 - f x)
      (fun _ x => Real.log (h.dualNorm x)) =
      varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun _ => 1) (fun _ x => Real.log (h.dualNorm x)) -
      varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) f (fun _ x => Real.log (h.dualNorm x)) := by
    refine SliceRegMassLimit.varInt_one_sub hCM hJ (fun _ => hω) hf hfc fun A hA => ?_
    have := hM n e h W F ℓ A (fun _ => 1) (fun _ => 1) (fun _ _ => 0) hW hF hℓ hA (fun _ _ _ => rfl)
      continuousOn_const (fun _ _ _ _ => rfl) (fun _ => contDiffOn_const)
    convert this using 2
    funext k x
    simp
  have hlinP : ∀ P ∈ (divCycle W u').support, varInt (P ⊔ Ideal.span {linForm ℓ - 1}) e (fun x => 1 - f x)
      (fun _ x => Real.log (h.dualNorm x)) =
      varInt (P ⊔ Ideal.span {linForm ℓ - 1}) e (fun _ => 1) (fun _ x => Real.log (h.dualNorm x)) -
      varInt (P ⊔ Ideal.span {linForm ℓ - 1}) e f (fun _ x => Real.log (h.dualNorm x)) := by
    intro P hP
    have hmin : P ⊔ Ideal.span {linForm ℓ - 1} ∈
        (W ⊔ Ideal.span {linForm ℓ - 1} ⊔ Ideal.span {linForm u'}).minimalPrimes :=
      himg ▸ Set.mem_image_of_mem _ (Finset.mem_coe.mpr hP)
    have hPp : (P ⊔ Ideal.span {linForm ℓ - 1}).IsPrime := hmin.1.1
    refine SliceRegMassLimit.varInt_one_sub hCM hPp (fun _ => smoothNear_log_dualNorm_slice h P ℓ) hf hfc
      fun A hA => ?_
    exact SliceMassFinite.proof hM n e h _ ℓ A hPp (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      (VarIntAdd.ringKrullDim_of_isFiniteProjection hA) hA
  have hL := hLC n e h W F u' ℓ f hW hF hu hℓ hℓP (smoothNear_of_contDiff hf) hfc
  have hSM := hSec n e h W F u' ℓ hW hF hu hℓ hℓP
  have key := hL.neg.add_const (varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) (fun _ => 1)
      (fun _ x => Real.log (h.dualNorm x)) -
    varInt (W ⊔ Ideal.span {linForm ℓ - 1}) (e + 1) f (fun _ x => Real.log (h.dualNorm x)))
  convert key.congr' ?_ using 2
  · rw [hSM, Finset.sum_congr rfl fun P hP => by rw [hlinP P hP]]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
    rw [hlinG ε hε, hlinω, SliceRegMassLimit.varInt_one_fsLogReg hC hS h W F u' ℓ hW hF hℓ hε]
    ring
end SliceRegMassLimit
end GroundTheory.Heights₂.Heights
