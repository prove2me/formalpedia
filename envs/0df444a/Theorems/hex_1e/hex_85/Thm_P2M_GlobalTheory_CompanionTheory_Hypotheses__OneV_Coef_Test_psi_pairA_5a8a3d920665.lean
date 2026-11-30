-- Prove2me | Theorems.hex_1e.hex_85.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psi_pairA_5a8a3d920665
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psi_pairA_5a8a3d920665
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:20:02.828596+00:00
-- url     : https://prove2.me/theorems/1e859dc7-0ba1-534a-b979-a8fec5319d03
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi pair A 5a8a3d920665: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi pair A 5a8a3d920665
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi pair A 5a8a3d920665 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test psi pair A 5a8a3d920665 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L67-L72

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_cd.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePi
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psi_pairA_5a8a3d920665 (ψ : AddChar (AF F) ℂ) (x : Ainf F) (y : Af F) :
    ψ (pairA F x y) = psiInf F ψ x * psiF ψ y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«psi_pairA» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_psi_pairA_5a8a3d920665
