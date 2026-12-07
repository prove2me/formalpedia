-- Prove2me | Theorems.hex_41.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_sfinite_coordW_6f2a745a777f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_sfinite_coordW_6f2a745a777f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:51.496607+00:00
-- url     : https://prove2.me/theorems/418dd006-d375-57cb-819e-eb76789a2ad1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler sfinite coord W 6f2a745a777f: P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler sfinite coord W 6f2a745a777f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler sfinite coord W 6f2a745a777f construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Dx Euler sfinite coord W 6f2a745a777f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsLocalApproximateIdentity.lean#L49-L57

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_sfinite_coordW_6f2a745a777f (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) {d : ℕ} (b : Module.Basis (Fin d) F E)
    (lf : Measure (Af F)) (hlf : lf.IsAddHaarMeasure) (n M : ℕ) : SFinite (coordW (Af F) b lf n M) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«DxEuler».«sfinite_coordW» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_DxEuler_sfinite_coordW_6f2a745a777f
