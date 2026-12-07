-- Prove2me | Theorems.hex_31.hex_31.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_one_sub_two_cpow_ne
-- name    : GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.one_sub_two_cpow_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:12.679203+00:00
-- url     : https://prove2.me/theorems/31315238-b88b-571c-8f9d-0a5121d5300a
-- title:
--   Rankin Selberg LFunction Analytic: one sub two cpow ne
-- statement:
--   The Rankin Selberg LFunction Analytic construction uses the one sub two cpow ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L39-L45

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

theorem GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.one_sub_two_cpow_ne {s : ℂ} (h : 0 < s.re) : 1 - (2 : ℂ) ^ s ≠ 0 := by sorry
