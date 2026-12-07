-- Prove2me | Theorems.hex_28.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_inv__b6641d7d5f3c
-- name    : P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_inv__b6641d7d5f3c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:29.105685+00:00
-- url     : https://prove2.me/theorems/2877bf64-ded8-5a8b-8412-5c4e542dd79d
-- title:
--   P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 inv  b6641d7d5f3c: P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 inv  b6641d7d5f3c
-- statement:
--   The P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 inv  b6641d7d5f3c construction uses the P2 M Global Theory Companion Theory Rankin Selberg LFunction Analytic Is Unit1 inv  b6641d7d5f3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L66-L68

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic

theorem P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_inv__b6641d7d5f3c {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {a : Fˣ →* ℂˣ} (ha : IsUnit1 a) : IsUnit1 a⁻¹ := by sorry

alias «GlobalTheory».«CompanionTheory».«RankinSelbergLFunctionAnalytic».«IsUnit1».«inv'» := P2M_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_IsUnit1_inv__b6641d7d5f3c
