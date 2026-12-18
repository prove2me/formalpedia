-- Prove2me | solution 1 for GlobalTheory.SiegelAvgCore.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:02.866718+00:00
-- url     : https://prove2.me/submissions/47de97ef-5fc6-4d7b-a06e-161340d7aae0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_68.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGlobalFactorStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPairDescentModelStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegralStatement
import Definitions.hex_e1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneLift
import Theorems.hex_4b.hex_1f.Thm_GlobalTheory_SiegelAvgCore_sliceAdm
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_9f.hex_7d.Thm_GlobalTheory_HeisSchA_schr_mem_schA
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_da.hex_be.Thm_GlobalTheory_T_adapted_pair_descent_model
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_T_seesaw_pair_restriction_global_factor
import Theorems.hex_51.hex_f8.Thm_GlobalTheory_T_trace_nondegenerate_partial_fourier_integral
import Theorems.hex_1c.hex_83.Thm_GlobalTheory_ThK_Adapt_slice_mem_schA
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SiegelAvgCore
namespace GlobalTheory.SiegelAvgCore
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ →
      ∀ (d' : Darboux (symp (cA σ) (-1) (incM F W.J) (incM F X.J)) (Fin n × Fin d)),
        (∀ x : Matrix (Fin n) (Fin d) (AE F E), d'.e xᵀ = M.co.e x) →
      ∀ (d₁' : Darboux (symp (cA σ) (-1) (incM F W₁.J) (incM F X.J)) (Fin n × Fin d₁)),
        (∀ x : Matrix (Fin n) (Fin d₁) (AE F E), d₁'.e xᵀ = M₁.co.e x) →
      ∀ (dd : Darboux (symp (cA σ) (-1) (incM F W.J) (dbl (incM F X.J))) ((Fin n × Fin d) ⊕ (Fin n × Fin d))),
        IsDblCoord (cA σ) (-1) (incM F W.J) (incM F X.J) d' dd →
      ∀ (dd₁ : Darboux (symp (cA σ) (-1) (incM F W₁.J) (dbl (incM F X.J))) ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁))),
        IsDblCoord (cA σ) (-1) (incM F W₁.J) (incM F X.J) d₁' dd₁ →
      ∀ ed : (((Fin n × Fin d) ⊕ (Fin n × Fin d) → AF F) → ℂ) →ₗ[ℂ] (((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁) → AF F) → ℂ),
        (∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)), ed Φ ∈ schA F ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁))) →
        (∀ (z : Matrix (Fin d₁) (Fin n ⊕ Fin n) (AE F E)), ∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)),
          ed (dd.rho B.ψ (incM F H'.ι * z) Φ) = dd₁.rho B.ψ z (ed Φ)) →
        (∀ (y : Fin n ⊕ Fin n → AE F E), ∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)),
          ed (dd.rho B.ψ (Matrix.vecMulVec (incV F H'.x) y) Φ) = ed Φ) →
        (∀ l ∈ (adeleClass F).adm ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁)), l ∘ₗ ed ∈ (adeleClass F).adm ((Fin n × Fin d) ⊕ (Fin n × Fin d))) →
        (∃ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)), ed Φ ≠ 0) →
      ∀ μ₁ : @Measure ((Fin n × Fin d₁) → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ₁ →
      ∀ μ : @Measure (Fin n → AE F E) (borel _), GlobalTheory.SiegelAvg.IsHaarB μ →
      ∀ g ∈ SB ((Fin n × Fin d) ⊕ (Fin n × Fin d) → FiniteAdeleRing (𝓞 F) F),
        ∃ T : SchwartzMap ((Fin n × Fin d) ⊕ (Fin n × Fin d) → NumberField.mixedEmbedding.mixedSpace F) ℂ →L[ℂ] ℂ,
          ∀ f : SchwartzMap ((Fin n × Fin d) ⊕ (Fin n × Fin d) → NumberField.mixedEmbedding.mixedSpace F) ℂ,
            (letI : MeasurableSpace (Fin n → AE F E) := borel _; Integrable (fun y => GlobalTheory.DiagSiegel.diagInt μ₁ (ed (GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g)))) μ) ∧
            (letI : MeasurableSpace (Fin n → AE F E) := borel _; ∫ y, GlobalTheory.DiagSiegel.diagInt μ₁ (ed (GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g))) ∂μ) = T f := by
  intro hP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hpair d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hpair₁ d' hd' d₁' hd₁'
    dd hdd dd₁ hdd₁ ed hmaps hheis hinv hadm hne μ₁ hμ₁ μ hμ g hg
  obtain ⟨κa, _, ε, C, S, hC, hS, hSa, hTheis, hTinv, hTne, htr⟩ := GlobalTheory.T.adapted_pair_descent_model hP F E σ B n d X W M χX χW om r s r' s' hpair
    d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hpair₁ d' hd' d₁' hd₁' dd hdd dd₁ hdd₁
  let T := LinearMap.funLeft ℂ ℂ (fun v => GlobalTheory.ThK.Adapt.glue ε 0 v) ∘ₗ S
  have hTap : ∀ Φ, T Φ = fun v => S Φ (GlobalTheory.ThK.Adapt.glue ε 0 v) := fun Φ => rfl
  have hT1 : ∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)), T Φ ∈ schA F ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁)) :=
    fun Φ hΦ => by rw [hTap]; exact GlobalTheory.ThK.Adapt.slice_mem_schA ε 0 (hS Φ hΦ)
  have hT2 : ∀ (z : Matrix (Fin d₁) (Fin n ⊕ Fin n) (AE F E)), ∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)),
      T (dd.rho B.ψ (incM F H'.ι * z) Φ) = dd₁.rho B.ψ z (T Φ) := fun z Φ hΦ => by
    rw [hTap, hTap]; exact hTheis z Φ hΦ
  have hT3 : ∀ (y : Fin n ⊕ Fin n → AE F E), ∀ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)),
      T (dd.rho B.ψ (Matrix.vecMulVec (incV F H'.x) y) Φ) = T Φ := fun y Φ hΦ => by
    rw [hTap, hTap]; exact funext (hTinv y Φ hΦ)
  have hT4 : ∀ l ∈ (adeleClass F).adm ((Fin n × Fin d₁) ⊕ (Fin n × Fin d₁)),
      l ∘ₗ T ∈ (adeleClass F).adm ((Fin n × Fin d) ⊕ (Fin n × Fin d)) := by
    intro l hl g' hg'
    obtain ⟨l', hl', e⟩ := hSa _ (sliceAdm ε l hl)
    obtain ⟨U, hU⟩ := hl' g' hg'
    exact ⟨U, fun f => by rw [← hU f, e _ (Submodule.subset_span ⟨f, g', hg', rfl⟩)]; rfl⟩
  have hT5 : ∃ Φ ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)), T Φ ≠ 0 := by
    obtain ⟨Φ, hΦ, h⟩ := hTne
    exact ⟨Φ, hΦ, h⟩
  obtain ⟨c, hc⟩ := GlobalTheory.T.seesaw_pair_restriction_global_factor hP F E σ B n d X W M χX χW om r s r' s' hpair d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hH hpair₁
    d' hd' d₁' hd₁' dd hdd dd₁ hdd₁ T hT1 hT2 hT3 hT4 hT5 ed hmaps hheis hinv hadm
  obtain ⟨hint, Λ, hΛ, hΛeq⟩ := GlobalTheory.T.trace_nondegenerate_partial_fourier_integral F E n ((Fin n × Fin d) ⊕ (Fin n × Fin d)) κa (Fin n × Fin d₁) ε C hC μ₁ hμ₁ μ hμ
  obtain ⟨l', hl', hl'eq⟩ := hSa Λ hΛ
  obtain ⟨U, hU⟩ := hl' g hg
  have hψ : IsStd B.ψ := hpair.base.std
  have hΦ : ∀ f : SchwartzMap ((Fin n × Fin d) ⊕ (Fin n × Fin d) → NumberField.mixedEmbedding.mixedSpace F) ℂ,
      pureA F f g ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)) := fun f => Submodule.subset_span ⟨f, g, hg, rfl⟩
  have key : ∀ f : SchwartzMap ((Fin n × Fin d) ⊕ (Fin n × Fin d) → NumberField.mixedEmbedding.mixedSpace F) ℂ,
      ∀ y : Fin n → AE F E,
      GlobalTheory.DiagSiegel.diagInt μ₁ (ed (GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g))) =
        c * GlobalTheory.DiagSiegel.diagInt μ₁ (fun v => S (pureA F f g) (GlobalTheory.ThK.Adapt.glue ε (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) v)) := by
    intro f y
    have hm : GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g) ∈ schA F ((Fin n × Fin d) ⊕ (Fin n × Fin d)) :=
      GlobalTheory.HeisSchA.schr_mem_schA B.ψ hψ (dd.e (Matrix.vecMulVec (incV F H'.y) (Sum.elim y y))) _ (hΦ f)
    rw [hc _ hm]
    have e1 : c • T (GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g)) =
        fun v => c * S (pureA F f g) (GlobalTheory.ThK.Adapt.glue ε (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) v) := by
      funext v
      rw [Pi.smul_apply, smul_eq_mul, hTap]
      exact congrArg (c * ·) (htr y _ (hΦ f) v)
    rw [e1]
    unfold GlobalTheory.DiagSiegel.diagInt
    letI : MeasurableSpace ((Fin n × Fin d₁) → AF F) := borel _
    exact integral_const_mul c _
  refine ⟨c • U, fun f => ?_⟩
  letI : MeasurableSpace (Fin n → AE F E) := borel _
  have hk : (fun y => GlobalTheory.DiagSiegel.diagInt μ₁ (ed (GlobalTheory.SiegelAvg.starFam dd B.ψ (incV F H'.y) y (pureA F f g)))) =
      fun y => c * GlobalTheory.DiagSiegel.diagInt μ₁ (fun v => S (pureA F f g) (GlobalTheory.ThK.Adapt.glue ε (fun k => ∑ j, Algebra.trace (AF F) (AE F E) (inclR (F := F) (AF F) (C k j) * y j)) v)) :=
    funext (key f)
  refine ⟨?_, ?_⟩
  · rw [hk]
    exact (hint _ (hS _ (hΦ f))).const_mul c
  · rw [hk, integral_const_mul, ← hΛeq _ (hS _ (hΦ f)), ← hl'eq _ (hΦ f), hU, ContinuousLinearMap.smul_apply, smul_eq_mul]
end GlobalTheory.SiegelAvgCore
