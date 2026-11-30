-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_proof_bb85d036550f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:07.039228+00:00
-- url     : https://prove2.me/submissions/ebd07384-2c2c-4bdc-97df-95b04eafb7b1

import Mathlib
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_16.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutBoundary
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutOffLimit
import Theorems.hex_57.hex_04.Thm_P2M_GroundTheory_Heights__Heights_SliceCutOffLimit_vecCons_eq_affine_f128c6b86fbe
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_09.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_FibreBound_proof_4038dff927b3
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_e9.hex_30.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_proof_e9b099c76968
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_e3.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_contDiffOn_log_dualNorm_e8475040d0f2
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_2b.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_contDiff_7cec4fd39f55
import Theorems.hex_80.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_hasCompactSupport_bc9ece2fd11b
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_14.hex_23.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_mem_Icc_57a0d0358e0c
import Theorems.hex_70.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_tendsto_one_799890543335
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
import Theorems.hex_63.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_contDiffOn_log_dualNorm_a92d55d266bf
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
namespace GroundTheory.Heights₂.Heights
namespace SliceCutOffLimit
theorem _root_.solution (hI : SliceIdeal.Statement) (hM : SliceFormMass.Statement)
    (hB : SliceCutBoundary.Statement) : SliceCutOffLimit.Statement := by
  intro n e h W g ℓ hW hg hℓ
  obtain ⟨hJ, hdim, -⟩ := hI n (e + 1) W g ℓ hW hg hℓ
  refine ⟨sliceCut h, SliceCut.contDiff h, SliceCut.hasCompactSupport h, fun F G hF0 hG0 hF hG => ?_⟩
  by_cases hA : ∃ A : Matrix (Fin (e + 1)) (Fin n) ℂ, IsFiniteProjection (W ⊔ Ideal.span {linForm ℓ - 1}) A
  · simp only [varInt, dif_pos hA]
    have hAs := hA.choose_spec
    generalize hA.choose = A at hAs ⊢
    have hne : zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}) ⊆ {x | x ≠ 0} := by
      rintro x hx rfl
      have h1 := hx (linForm ℓ - 1) (Ideal.mem_sup_right (Ideal.subset_span rfl))
      simp [linForm] at h1
    have hnear : ∀ f : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ f {x | x ≠ 0} →
        SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1})) f := fun f hf =>
      ⟨{x | x ≠ 0}, isOpen_ne, hne, hf⟩
    have hpot : ∀ f : (Fin n → ℂ) → ℝ, ContDiffOn ℝ ∞ f {x | x ≠ 0} →
        ∀ i, SmoothNear (zeroSet (W ⊔ Ideal.span {linForm ℓ - 1}))
          (vecCons f (fun (_ : Fin e) x => Real.log (h.dualNorm x)) i) := by
      intro f hf i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hnear f hf
      · simpa using hnear _ h.contDiffOn_log_dualNorm
    have hint : ∀ f f' : (Fin n → ℂ) → ℝ, (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → f (t • x) = f x) →
        ContDiffOn ℝ ∞ f {x | x ≠ 0} → (∀ (t : ℂ) (x : Fin n → ℂ), t ≠ 0 → f' (t • x) = f' x) →
        ContDiffOn ℝ ∞ f' {x | x ≠ 0} →
        Integrable (chartAbsDens (W ⊔ Ideal.span {linForm ℓ - 1}) A f
          (vecCons f' fun _ x => Real.log (h.dualNorm x))) := by
      intro f f' hf0 hf hf'0 hf'
      rw [SliceCutOffLimit.vecCons_eq_affine h f']
      refine hM n e h W g ℓ A f _ _ hW hg hℓ hAs hf0 hf.continuousOn (fun k t x ht => ?_) (fun k => ?_)
      · refine Fin.cases ?_ (fun i => ?_) k
        · simpa using hf'0 t x ht
        · simp
      · refine Fin.cases ?_ (fun i => ?_) k
        · simpa using hf'
        · simpa using contDiffOn_const
    have hD := fun (f : (Fin n → ℂ) → ℝ) (f' : (Fin n → ℂ) → ℝ) hf0 hf hf'0 hf' =>
      CutOffDominated.proof n (e + 1) _ A 1 (sliceCut h) f (vecCons f' fun _ x => Real.log (h.dualNorm x))
        hJ hdim hAs one_ne_zero (SliceCut.measurable h) (SliceCut.mem_Icc h)
        (fun x _ _ => SliceCut.tendsto_one h x) (hf.continuousOn.mono hne) (hpot f' hf')
        (hint f f' hf0 hf hf'0 hf')
    refine ⟨hD F G hF0 hF hG0 hG, ?_⟩
    have h1 := (hD G F hG0 hG hF0 hF).add (hB n e h W g ℓ A F G hW hg hℓ hAs hF0 hG0 hF hG)
    simpa using h1
  · simp only [varInt, dif_neg hA]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
end SliceCutOffLimit
end GroundTheory.Heights₂.Heights
