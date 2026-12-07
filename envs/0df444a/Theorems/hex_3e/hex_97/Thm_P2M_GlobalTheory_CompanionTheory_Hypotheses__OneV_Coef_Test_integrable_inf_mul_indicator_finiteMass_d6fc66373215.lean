-- Prove2me | Theorems.hex_3e.hex_97.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integrable_inf_mul_indicator_finiteMass_d6fc66373215
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integrable_inf_mul_indicator_finiteMass_d6fc66373215
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:04.875487+00:00
-- url     : https://prove2.me/theorems/3e977e55-04c9-56f3-9a15-318136415ec8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integrable inf mul indicator finite Mass d6fc66373215: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integrable inf mu
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integrable inf mul indicator finite Mass d6fc66373215 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integrable inf mul indicator finite Mass d6fc66373215 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsRealApproximateIdentity.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsRealApproximateIdentity.lean#L12-L23

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_69.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsRealApproximateIdentity
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integrable_inf_mul_indicator_finiteMass_d6fc66373215 : ∀ (F : Type) [Field F] [NumberField F] (db : Measure (AF F)) (laminf : Measure (Ainf F)) (lf : Measure (Af F)), laminf.IsAddHaarMeasure → lf.IsAddHaarMeasure → ∀ e : (Ainf F × Af F) ≃ᵐ AF F, (∀ p, e p = pairA F p.1 p.2) → MeasurePreserving e (laminf.prod lf) db → ∀ (g : Ainf F → ℂ) (B : Set (Af F)), Integrable g laminf → MeasurableSet B → lf B ≠ ⊤ → Integrable (fun y => g (fstA F y) * B.indicator (fun _ => (1 : ℂ)) (sndA F y)) db := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«integrable_inf_mul_indicator_finiteMass» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integrable_inf_mul_indicator_finiteMass_d6fc66373215
