-- Prove2me | Theorems.hex_1d.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfLim_tendsto_fouInf_div_integral_6ec02bd96919
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfLim_tendsto_fouInf_div_integral_6ec02bd96919
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:11.926043+00:00
-- url     : https://prove2.me/theorems/1dbc6132-a93c-5609-a730-955c84bcffb4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Lim tendsto fou Inf div integral 6ec02bd96919: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Lim tendsto fou I
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Lim tendsto fou Inf div integral 6ec02bd96919 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Lim tendsto fou Inf div integral 6ec02bd96919 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NormalisedFourierBumpLimit.lean#L14-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NormalisedFourierBumpLimit.lean#L14-L65

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_f6.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NormalisedFourierBumpLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test.InfLim

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfLim_tendsto_fouInf_div_integral_6ec02bd96919 : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ laminf : Measure (Ainf F), laminf.IsAddHaarMeasure → ∀ ρ : ℕ → Ainf F → ℝ, (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ (∀ y, 0 ≤ ρ k y) ∧ 0 < ∫ y, ρ k y ∂laminf) → Filter.Tendsto (fun k => tsupport (ρ k)) Filter.atTop (nhds (0 : Ainf F)).smallSets → ∀ t : Ainf F, Filter.Tendsto (fun k => fouInf ψ laminf (ρ k) t / ((∫ y, ρ k y ∂laminf : ℝ) : ℂ)) Filter.atTop (nhds 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«InfLim».«tendsto_fouInf_div_integral» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfLim_tendsto_fouInf_div_integral_6ec02bd96919
