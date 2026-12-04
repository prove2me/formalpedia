-- Prove2me | solution 1 for PositivityTheory.RL.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:40:59.557645+00:00
-- url     : https://prove2.me/submissions/de27cd2d-3eed-436a-8f65-21eaf7cd9ce2

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Theorems.hex_d0.hex_0d.Thm_PositivityTheory_RL_exists_moved
import Theorems.hex_e0.hex_54.Thm_PositivityTheory_RL_im_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) :
    ∃ s : (InfinitePlace F → ℂ) → AE F E, Continuous s ∧ ∀ z, At (evI F) (s z) ∧ ∀ w, piInf (τ w) (s z) = z w := by
  obtain ⟨β, hβ⟩ := PositivityTheory.RL.exists_moved h
  haveI : IsTotallyReal F := h.1
  have him : ∀ w, ((τ w).1 β).im ≠ 0 := fun w => PositivityTheory.RL.im_ne_zero h hβ _
  let e : ∀ w : InfinitePlace F, w.Completion ≃ᵢ ℝ := fun w =>
    InfinitePlace.Completion.isometryEquivRealOfIsReal (IsTotallyReal.isReal w)
  have he : ∀ w a, InfinitePlace.Completion.extensionEmbedding w a = ((e w a : ℝ) : ℂ) := fun w a =>
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (IsTotallyReal.isReal w) a).symm
  let infA : (∀ w : InfinitePlace F, w.Completion) → AF F := fun c => ((c : Ainf F), (0 : Af F))
  have hinfc : Continuous infA := continuous_id.prodMk continuous_const
  have hmul : ∀ (u : AF F), evI F u = 0 → ∀ c : (∀ w : InfinitePlace F, w.Completion), u * infA c = 0 := by
    intro u hu c
    have h1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (by rw [map_zero]; exact hu)
    refine Prod.ext ?_ ?_
    · change u.1 * _ = 0
      rw [h1, zero_mul]
    · change u.2 * 0 = 0
      rw [mul_zero]
  let s : (InfinitePlace F → ℂ) → InfinitePlace F → ℝ := fun z w => (z w).im / ((τ w).1 β).im
  let r : (InfinitePlace F → ℂ) → InfinitePlace F → ℝ := fun z w => (z w).re - s z w * ((τ w).1 β).re
  have hs : ∀ w, Continuous fun z => s z w := fun w => by fun_prop
  have hr : ∀ w, Continuous fun z => r z w := fun w => by fun_prop
  refine ⟨fun z => infA (fun w => (e w).symm (r z w)) • ((1 : AF F) ⊗ₜ[F] (1 : E)) +
    infA (fun w => (e w).symm (s z w)) • ((1 : AF F) ⊗ₜ[F] β), ?_, fun z => ⟨?_, fun w => ?_⟩⟩
  · have : ContinuousAdd (AE F E) := IsModuleTopology.toContinuousAdd (AF F) _
    have : ContinuousSMul (AF F) (AE F E) := inferInstance
    have c1 : Continuous fun z => infA (fun w => (e w).symm (r z w)) :=
      hinfc.comp (continuous_pi fun w => (e w).symm.continuous.comp (hr w))
    have c2 : Continuous fun z => infA (fun w => (e w).symm (s z w)) :=
      hinfc.comp (continuous_pi fun w => (e w).symm.continuous.comp (hs w))
    exact (c1.smul (continuous_const (y := ((1 : AF F) ⊗ₜ[F] (1 : E) : AE F E)))).add
      (c2.smul (continuous_const (y := ((1 : AF F) ⊗ₜ[F] β : AE F E))))
  · intro u hu
    rw [smul_add, smul_smul, smul_smul, hmul u hu, hmul u hu, zero_smul, zero_smul, add_zero]
  · have hc : ∀ (c : ∀ w : InfinitePlace F, w.Completion) (y : E),
        piInf (τ w) (infA c • ((1 : AF F) ⊗ₜ[F] y)) = ((e w (c w) : ℝ) : ℂ) * (τ w).1 y := fun c y => by
      rw [← he, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rfl
    rw [map_add, hc, hc]
    simp only [(e w).apply_symm_apply, map_one, mul_one]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, r]; ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, s]
      have := him w
      field_simp
      ring
