-- Prove2me | Theorems.hex_2d.hex_ba.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_localChar_inv
-- name    : GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.localChar_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:29.223765+00:00
-- url     : https://prove2.me/theorems/2dba7ff9-17ec-566a-8878-80fcd0c48ca4
-- title:
--   Rankin Selberg LFunction Analytic: local Char inv
-- statement:
--   The Rankin Selberg LFunction Analytic construction uses the local Char inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L70-L76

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

theorem GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.localChar_inv (c : HeckeCharacter ℚ) (v : Pl) : localChar c⁻¹ v = (localChar c v)⁻¹ := by sorry
