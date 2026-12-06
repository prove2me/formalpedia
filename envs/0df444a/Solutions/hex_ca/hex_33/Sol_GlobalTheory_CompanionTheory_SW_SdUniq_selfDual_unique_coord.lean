-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SdUniq.selfDual_unique_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:32.68343+00:00
-- url     : https://prove2.me/submissions/ade8e27f-a110-4f29-af4f-8dec58838302

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSelfDualMeasuresFinitePlace
import Definitions.hex_b5.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualSymmetricFormUnique
import Theorems.hex_89.hex_73.Thm_GlobalTheory_CompanionTheory_SW_SdUniq_not_selfDual_one
import Theorems.hex_86.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_SdUniq_chiV_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_f6.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_LocFv_isLocR_Fv
import Theorems.hex_70.hex_33.Thm_GlobalTheory_SelfDualFinite_existsUnique_of_bilin
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SdUniq
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.SdUniq
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (v : HeightOneSpectrum (𝓞 F)) (k : Measure (Fv F v)), SelfDual k (fun s t => psiV F ψ v (s * t)) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F), A.IsSymm → A.det ≠ 0 → ∀ μ ν : Measure (ι → Fv F v), SelfDual μ (fun x y => psiV F ψ v (x ⬝ᵥ (A.map (algebraMap F (Fv F v)) *ᵥ y))) → SelfDual ν (fun x y => psiV F ψ v (x ⬝ᵥ (A.map (algebraMap F (Fv F v)) *ᵥ y))) → μ = ν := by
  intro F _ _ ψ hψ v k hk ι _ _ A hA hdet μ ν hμ hν
  obtain ⟨h1, h2, h3, h4, -⟩ := GlobalTheory.CompanionTheory.SW.LocFv.isLocR_Fv F v
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  have hc : Continuous (chiV F ψ v) :=
    hψ.1.comp (Continuous.prodMk continuous_const (GlobalTheory.AdelicU.continuous_singleFin v))
  have hu : ∀ t, ‖chiV F ψ v t‖ = 1 := fun t => hψ.2.1 _
  have hne : ∃ t, chiV F ψ v t ≠ 1 := by
    by_contra hcon
    push Not at hcon
    refine not_selfDual_one (Fv F v) k ?_
    have e : (fun s t : Fv F v => psiV F ψ v (s * t)) = fun _ _ => (1 : ℂ) := by
      funext s t
      exact hcon _
    rwa [e] at hk
  set M : Matrix ι ι (Fv F v) := A.map (algebraMap F (Fv F v)) with hM
  have hMs : Mᵀ = M := by
    rw [hM, ← Matrix.transpose_map, hA.eq]
  have hMd : M.det ≠ 0 := by
    have : M.det = algebraMap F (Fv F v) A.det := by
      rw [hM]; exact (RingHom.map_det (algebraMap F (Fv F v)) A).symm
    rw [this]
    exact (map_ne_zero _).2 hdet
  have hs : ∀ x y, Matrix.toBilin' M x y = Matrix.toBilin' M y x := by
    intro x y
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, hMs]
  have hn : ∀ x, (∀ y, Matrix.toBilin' M x y = 0) → x = 0 := by
    intro x hx
    refine Matrix.eq_zero_of_vecMul_eq_zero hMd ?_
    refine dotProduct_eq_zero _ fun w => ?_
    rw [← Matrix.dotProduct_mulVec, ← Matrix.toBilin'_apply']
    exact hx w
  have huniq := GlobalTheory.SelfDualFinite.existsUnique_of_bilin v (chiV F ψ v) hc hu hne (ι → Fv F v)
    (Matrix.toBilin' M) hs hn
  have e : (fun x y : ι → Fv F v => chiV F ψ v (Matrix.toBilin' M x y)) =
      fun x y => psiV F ψ v (x ⬝ᵥ (M *ᵥ y)) := by
    funext x y
    rw [Matrix.toBilin'_apply', chiV_apply]
  rw [e] at huniq
  exact huniq.unique ⟨hμ.1, hμ.2⟩ ⟨hν.1, hν.2⟩
end GlobalTheory.CompanionTheory.SW.SdUniq
