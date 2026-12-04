-- Prove2me | solution 1 for GlobalTheory.SnMass.Inhab.inhabitants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:03:32.038481+00:00
-- url     : https://prove2.me/submissions/14b8f757-c501-4f2f-b4a3-7a51be1b7f8b

import Mathlib
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitaryAdelicVolumeMeasure
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_00.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_OneAddZeta21PowSevenAddPowFourteenEqZero
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_77.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumPlacesEqTrace
import Theorems.hex_93.hex_81.Thm_GlobalTheory_SnMass_Inhab_exists_isStdChar
import Theorems.hex_63.hex_37.Thm_GlobalTheory_SnMass_Inhab_exists_globData
import Theorems.hex_67.hex_72.Thm_GlobalTheory_SnMass_Inhab_exists_globData_std
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_57.hex_1f.Thm_GlobalTheory_StdAdelicChar_exists_isStdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants GlobalTheory.SgAlg GlobalTheory.SgGlob
open Formalism.MainNotions.S (IsHaarOn)
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Inhab
namespace GlobalTheory.SnMass.Inhab
theorem _root_.solution :
    (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
      IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) →
      ∀ (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E)
        (Λ : Submodule (𝓞 E) (Fin (2 * r + k + 1) → E))
        (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
        (μw : InfinitePlace E → Measure (Mt k r)),
        IsHermND σ J → GlobalTheory.SgGlob.SelfDual (σ : E →+* E) J Λ → IsModelAt J A →
        (∀ w, IsHaarOn (UH (Hpk k r)) (μw w)) → ∃ V₀, V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧ GlobData σ J Λ A μw V₀) ∧
    (∃ (_ : IsCMField (CyclotomicField 21 ℚ)), ∀ k r : ℕ, ∃ (μ : Measure (Mt k r)) (V₀ : ℝ≥0∞), V₀ ≠ 0 ∧ V₀ ≠ ⊤ ∧
      GlobData (F := maximalRealSubfield (CyclotomicField 21 ℚ))
        (IsCMField.complexConj (CyclotomicField 21 ℚ) : CyclotomicField 21 ℚ →ₐ[_] CyclotomicField 21 ℚ)
        (hStd (CyclotomicField 21 ℚ) k r) (intLat _ _) (fun _ => 1) (fun _ => μ) V₀) ∧
    ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∃ ψ, IsStdChar F ψ :=
  ⟨fun _ _ _ _ _ _ _ σ hcm hu _ _ J Λ A μw => exists_globData σ J Λ A μw hcm hu,
    ⟨inferInstance, exists_globData_std _ _
      ⟨inferInstance, inferInstance, Algebra.IsQuadraticExtension.finrank_eq_two _ _,
        fun τ x => IsCMField.complexEmbedding_complexConj _ τ x⟩
      GlobalTheory.HostModel.unramified_E21_over_maximalRealSubfield.formallyUnramified⟩,
    fun F _ _ _ => exists_isStdChar F⟩
end GlobalTheory.SnMass.Inhab
