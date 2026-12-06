-- Prove2me | solution 1 for GlobalTheory.T.exists_realChart_adeleTensor_admissibleCMBase
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:24:32.920233+00:00
-- url     : https://prove2.me/submissions/a9cdf3e3-61d0-4140-ba19-0a60910ee8cd

import Mathlib
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBaseStatement
import Theorems.hex_de.hex_3a.Thm_Formalism_L2_Fam_ThC_isInfEmb_unique
import Theorems.hex_df.hex_7f.Thm_Formalism_L2_Fam_ThC_pairE_eta
import Theorems.hex_e0.hex_20.Thm_Formalism_L2_Fam_ThC_projAt_isInfEmb
import Theorems.hex_16.hex_c2.Thm_Formalism_L2_Fam_ThC_projAt_tmul
import Theorems.hex_88.hex_36.Thm_GlobalTheory_RealWeilF_CMChart_compF_eq
import Theorems.hex_e0.hex_20.Thm_GlobalTheory_RealWeilF_CMChart_continuous_embA
import Theorems.hex_26.hex_2d.Thm_GlobalTheory_RealWeilF_CMChart_continuous_rho
import Theorems.hex_0e.hex_ec.Thm_GlobalTheory_RealWeilF_CMChart_exists_gen
import Theorems.hex_41.hex_0f.Thm_GlobalTheory_RealWeilF_CMChart_finPart_embA
import Theorems.hex_b8.hex_f8.Thm_GlobalTheory_RealWeilF_CMChart_infPart_embA
import Theorems.hex_ba.hex_ce.Thm_GlobalTheory_RealWeilF_CMChart_rc_rho
import Theorems.hex_f9.hex_65.Thm_GlobalTheory_RealWeilF_CMChart_tensor_span
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
namespace GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_chart_of_cm {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (tau : InfinitePlace F → (E →+* ℂ))
    (htau : ∀ w, plF (F := F) (tau w) = w) (θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)) (hθ : IsInfFamF tau θ) :
    ∃ ι : (InfinitePlace F → ℂ) →+ AEF F E, IsChartF θ ι := by
  haveI : IsTotallyReal F := h.1
  obtain ⟨δ, hδ, hsp⟩ := exists_gen h
  have hθ' : ∀ w (a : Ainf F) (x : E), θ w (a ⊗ₜ[F] x) = (rc w (a w) : ℝ) * tau w x := by
    intro w a x
    rw [isInfEmb_unique (tau w) (hθ w) (projAt_isInfEmb (tau w)), projAt_tmul, compF_eq _ w (htau w)]
  let c : InfinitePlace F → ℂ := fun w => tau w δ
  let ι : (InfinitePlace F → ℂ) →+ AEF F E :=
    (embA 1).comp (rho.comp (fstC c)) + (embA δ).comp (rho.comp (sndC c))
  have hι : ∀ z, ι z = embA 1 (rho (fstC c z)) + embA δ (rho (sndC c z)) := fun _ => rfl
  refine ⟨ι, ?_, fun z => ?_, fun z w => ?_, fun a hf hi => ?_⟩
  · have c2 : ∀ w, Continuous fun z : InfinitePlace F → ℂ => (z w).im / (c w).im := fun w =>
      (Complex.continuous_im.comp (continuous_apply w)).div_const _
    have c1 : Continuous (fstC c) :=
      continuous_pi fun w => (Complex.continuous_re.comp (continuous_apply w)).sub ((c2 w).mul continuous_const)
    have c3 : Continuous (sndC c) := continuous_pi c2
    exact ((continuous_embA _).comp (continuous_rho.comp c1)).add ((continuous_embA _).comp (continuous_rho.comp c3))
  · rw [hι, RingHom.map_add, finPart_embA, finPart_embA, add_zero]
  · rw [hι, RingHom.map_add, infPart_embA, infPart_embA, RingHom.map_add, hθ', hθ', rc_rho, rc_rho, map_one, mul_one]
    have h0 : (c w).im ≠ 0 := hδ _
    show (((z w).re - (z w).im / (c w).im * (c w).re : ℝ) : ℂ) + (((z w).im / (c w).im : ℝ) : ℂ) * c w = z w
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; ring
    · rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add, div_mul_cancel₀ _ h0]
  · obtain ⟨b₀, b₁, hb⟩ := tensor_span δ hsp (infPartF F E a)
    have key : ∀ w, rc w (b₀ w) = 0 ∧ rc w (b₁ w) = 0 := by
      intro w
      have e := hi w
      rw [hb, RingHom.map_add, hθ', hθ', map_one, mul_one] at e
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add, Complex.zero_im] at e2
      have e3 := (mul_eq_zero.1 e2).resolve_right (hδ _)
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, e3, zero_mul, add_zero, Complex.zero_re] at e1
      exact ⟨e1, e3⟩
    have z0 : b₀ = 0 := funext fun w => (rc w).map_eq_zero_iff.1 (key w).1
    have z1 : b₁ = 0 := funext fun w => (rc w).map_eq_zero_iff.1 (key w).2
    rw [z0, z1, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero] at hb
    have hp : pairE (infPartF F E a) (finPartF F E a) = a := pairE_eta a
    rw [← hp, hb, hf]
    simp [pairE]
end GlobalTheory.RealWeilF.CMChart
end
end
section
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
namespace GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_chartF : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ),
      IsInfFamF (fun w : InfinitePlace F => (B.emb w).1) θ → ∃ ι : (InfinitePlace F → ℂ) →+ AEF F E, IsChartF θ ι := by
  intro F E _ _ _ _ _ σ B hB θ hθ
  refine exists_chart_of_cm hB.cm (fun w => (B.emb w).1) (fun w => ?_) θ hθ
  show InfinitePlace.mk ((B.emb w).1.comp (algebraMap F E)) = w
  rw [(B.emb w).2, InfinitePlace.mk_embedding]
end GlobalTheory.RealWeilF.CMChart
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E), B.IsGood σ → ∀ θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ),
      IsInfFamF (fun w : InfinitePlace F => (B.emb w).1) θ → ∃ ι : (InfinitePlace F → ℂ) →+ AEF F E, IsChartF θ ι := by
  first | exact @GlobalTheory.RealWeilF.CMChart.exists_chartF | exact GlobalTheory.RealWeilF.CMChart.exists_chartF | (intros; apply GlobalTheory.RealWeilF.CMChart.exists_chartF <;> assumption)
