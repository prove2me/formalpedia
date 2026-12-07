-- Prove2me | Theorems.hex_1d.hex_e4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_singleV_mul_box_b54ef3a00e94
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_singleV_mul_box_b54ef3a00e94
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:51.122563+00:00
-- url     : https://prove2.me/theorems/1de4bbe5-c026-5925-9915-da88cdb304b6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test single V mul box b54ef3a00e94: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test single V mul box b54ef3a00e94
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test single V mul box b54ef3a00e94 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test single V mul box b54ef3a00e94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemAnnihilatorSmallBallEventually.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MemAnnihilatorSmallBallEventually.lean#L24-L31

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalAnnihilatorSelfDualVolumeStatement
import Definitions.hex_20.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemAnnihilatorSmallBallEventually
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
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_singleV_mul_box_b54ef3a00e94 (v : HeightOneSpectrum (𝓞 F)) (s : Fv F v) (b : Af F) :
    singleV F v s * b = singleV F v (s * b v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«singleV_mul_box» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_singleV_mul_box_b54ef3a00e94
