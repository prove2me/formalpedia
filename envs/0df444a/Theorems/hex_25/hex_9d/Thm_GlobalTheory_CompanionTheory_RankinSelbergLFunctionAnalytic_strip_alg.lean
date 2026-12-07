-- Prove2me | Theorems.hex_25.hex_9d.Thm_GlobalTheory_CompanionTheory_RankinSelbergLFunctionAnalytic_strip_alg
-- name    : GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.strip_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:10:48.761274+00:00
-- url     : https://prove2.me/theorems/259d2b30-9360-595e-aa17-26b98342944e
-- title:
--   Rankin Selberg LFunction Analytic: strip alg
-- statement:
--   The Rankin Selberg LFunction Analytic construction uses the strip alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L47-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLFunctionAnalytic.lean#L47-L60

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

theorem GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.strip_alg {s A Bq C G G' T T' sg gm g3 gr Es Ep Ls Lp Λs Λp R Bf : ℂ}
    (e1 : (s - 1) ^ 2 * Es = Bq * (C * G * T) * Λs * Ls)
    (e2 : s ^ 2 * Ep = A * (C * G' * T') * Λp * Lp)
    (e3 : A * Es = Bq * Ep) (e6 : T' = sg * gm * g3 * T)
    (e4 : -s * Ls * R = (s - 1) * Bf * gm * Lp)
    (e5 : sg * G' * R = gr * G * Bf)
    (hA : A ≠ 0) (hB : Bq ≠ 0) (hC : C ≠ 0) (hG : G ≠ 0) (hs : s - 1 ≠ 0) (hBf : Bf ≠ 0) (hgm : gm ≠ 0) :
    Lp * T * (-s * Λs - (s - 1) * (gr * g3) * Λp) = 0 := by sorry
