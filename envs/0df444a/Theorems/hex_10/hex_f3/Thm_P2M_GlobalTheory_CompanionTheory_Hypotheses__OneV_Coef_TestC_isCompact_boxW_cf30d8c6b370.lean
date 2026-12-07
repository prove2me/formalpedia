-- Prove2me | Theorems.hex_10.hex_f3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isCompact_boxW_cf30d8c6b370
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isCompact_boxW_cf30d8c6b370
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:01.039607+00:00
-- url     : https://prove2.me/theorems/10f33778-71b2-58ae-bc28-582c3bf11a6f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test C is Compact box W cf30d8c6b370: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test C is Compact box W cf30d8c6b370
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test C is Compact box W cf30d8c6b370 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test C is Compact box W cf30d8c6b370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestTContinuousHasCompactSupport.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestTContinuousHasCompactSupport.lean#L43-L52

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b1.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordForm
import Definitions.hex_df.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNorm
import Definitions.hex_7b.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAdelicHaarCovolumeOne
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_e2.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualProdIff
import Definitions.hex_f5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestTContinuousHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.TestN
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.TestC
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isCompact_boxW_cf30d8c6b370 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) (hU : ∀ v, IsCompact (U v))
    (v : HeightOneSpectrum (𝓞 F)) : IsCompact (boxW S U v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«TestC».«isCompact_boxW» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_TestC_isCompact_boxW_cf30d8c6b370
