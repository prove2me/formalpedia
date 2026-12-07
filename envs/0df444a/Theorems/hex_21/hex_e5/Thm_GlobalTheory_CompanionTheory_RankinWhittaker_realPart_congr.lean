-- Prove2me | Theorems.hex_21.hex_e5.Thm_GlobalTheory_CompanionTheory_RankinWhittaker_realPart_congr
-- name    : GlobalTheory.CompanionTheory.RankinWhittaker.realPart_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:24.452138+00:00
-- url     : https://prove2.me/theorems/21e5cba8-1da5-5974-aedb-88293a150d0d
-- title:
--   Rankin Whittaker: real Part congr
-- statement:
--   The Rankin Whittaker construction uses the real Part congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L21-L28

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct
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
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3 Ad3.R
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinWhittaker

theorem GlobalTheory.CompanionTheory.RankinWhittaker.realPart_congr {g g' : G2} (h : ∀ w, infAt w g = infAt w g') : realPart g = realPart g' := by sorry
