-- Prove2me | Theorems.hex_3a.hex_9f.Thm_GlobalTheory_CompanionTheory_CuspGA_dia_sw_sq
-- name    : GlobalTheory.CompanionTheory.CuspGA.dia_sw_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:39.930802+00:00
-- url     : https://prove2.me/theorems/3a9f2fa8-9108-585a-968b-4b5f2c01b1f3
-- title:
--   Cusp GA: dia sw sq
-- statement:
--   The Cusp GA construction uses the dia sw sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConverseTheoremCuspidality.lean#L73-L78

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_7b.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure)
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGA

theorem GlobalTheory.CompanionTheory.CuspGA.dia_sw_sq : dia sw * dia sw = 1 := by sorry
