-- Prove2me | Theorems.hex_30.hex_f0.Thm_GlobalTheory_CompanionTheory_RSUnfold_mirabolic_mul_iwasawa_coordinates
-- name    : GlobalTheory.CompanionTheory.RSUnfold.mirabolic_mul_iwasawa_coordinates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:37.249005+00:00
-- url     : https://prove2.me/theorems/30f0969a-8fa1-5ef9-a91b-73fccff99970
-- title:
--   RSUnfold: mirabolic mul iwasawa coordinates
-- statement:
--   The RSUnfold construction uses the mirabolic mul iwasawa coordinates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L60-L68

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold

theorem GlobalTheory.CompanionTheory.RSUnfold.mirabolic_mul_iwasawa_coordinates (α : ℚˣ) (b : ℚ) (x : 𝔸[ℚ]) (a z : Jd) (κ : G2) :
    dia2 (pp α b) * pt x a z κ =
      pt ((pri α : 𝔸[ℚ]) * (x + algebraMap ℚ 𝔸[ℚ] b)) (pri α * a) z κ := by sorry
