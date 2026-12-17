-- Prove2me | Theorems.hex_2e.hex_a3.Thm_GlobalTheory_RSUnfold_lintegral_theta_eq_whit
-- name    : GlobalTheory.RSUnfold.lintegral_theta_eq_whit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:39:00.320929+00:00
-- url     : https://prove2.me/theorems/2ea3b26e-058b-5240-9eeb-7e1b423a4a7c
-- title:
--   RSUnfold: lintegral theta eq whit
-- statement:
--   The RSUnfold construction uses the lintegral theta eq whit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralRankinSelbergThetaEqWhittakerUnfolding.lean#L219-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LintegralRankinSelbergThetaEqWhittakerUnfolding.lean#L219-L279

import Mathlib
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_bd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolicStatement
import Definitions.hex_b7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolicStatement
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_4f.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LeviEmbMemNormalizerLower
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicCharStatement
import Definitions.hex_54.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittakerStatement
import Definitions.hex_f6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalBlockAverageLastColumnEqZeroStatement
import Definitions.hex_aa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralRankinSelbergThetaEqWhittakerUnfolding
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped ENNReal nonZeroDivisors NNReal
noncomputable section
open GlobalTheory.RSUnfoldW GlobalTheory.CuspGeneric GlobalTheory.MirTower

theorem GlobalTheory.RSUnfold.lintegral_theta_eq_whit : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (ℓ : Fin a), (ℓ : ℕ) + 1 = a →
    ∀ (π : CuspSub E a), π.IsUnitary → ∀ (F : GA E a → ℂ), F ∈ GlobalTheory.JSW.mspanR π →
    ∀ (Φ : (Fin a → Cinf E) → ℂ), Continuous Φ → HasCompactSupport Φ → tsupport Φ ⊆ GlobalTheory.RSTheta.rowSet E ℓ →
    ∀ (J : (FractionalIdeal (𝓞 E)⁰ E)ˣ) (η : Fin a → Af E) (μ : Measure (GA E a)) [μ.IsHaarMeasure] (𝓕 𝓕₀ : Set (GA E a)),
    IsFundamentalDomain (ratGL E a).range 𝓕 μ → IsFundamentalDomain (GlobalTheory.CellDec.NE E a) 𝓕₀ μ → ∀ x : ℝ,
    ∫⁻ g in 𝓕, (∑' ξ : {ξ : Fin a → E // ξ ≠ 0}, ‖GlobalTheory.RSTheta.rsPsi ℓ F F Φ J η g ((fun j => algebraMap E (Ad E) (ξ.1 j)) ᵥ* g.val)‖ₑ) * ENNReal.ofReal ((ideleModule E (GeneralLinearGroup.det g) : ℝ) ^ x) ∂μ =
    ∫⁻ g in 𝓕₀, ‖GlobalTheory.RSTheta.rsPsi ℓ (GlobalTheory.JSW.whit F) (GlobalTheory.JSW.whit F) Φ J η g (g.val ℓ)‖ₑ * ENNReal.ofReal ((ideleModule E (GeneralLinearGroup.det g) : ℝ) ^ x) ∂μ := by sorry
