-- Prove2me | Theorems.hex_39.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_coordW_congr_927b234316c3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_coordW_congr_927b234316c3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:48:13.985274+00:00
-- url     : https://prove2.me/theorems/399112df-7846-5a18-b6b7-52126e8f17c6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler coord W congr 927b234316c3: P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler coord W congr 927b234316c3
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler coord W congr 927b234316c3 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler coord W congr 927b234316c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L145-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L145-L151

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_51.hex_91.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsFiniteAdeleHaarNormalized
import Definitions.hex_3e.hex_96.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsEqAdelicCharMul
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.DxEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GroundTheory.Global
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing GroundTheory.Global.measurableSpace_infiniteAdeleRing
omit [NumberField E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_coordW_congr_927b234316c3 {F : Type} [Field F] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R]
    {m₁ m₂ : MeasurableSpace R} (h : m₁ = m₂) (l₁ : @Measure R m₁) (l₂ : @Measure R m₂) (hl : ∀ s, l₁ s = l₂ s)
    {d : ℕ} (b : Module.Basis (Fin d) F E) (n M : ℕ) :
    @coordW F E _ _ _ R _ _ _ m₁ d b l₁ n M = @coordW F E _ _ _ R _ _ _ m₂ d b l₂ n M := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«DxEuler».«coordW_congr» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_coordW_congr_927b234316c3
