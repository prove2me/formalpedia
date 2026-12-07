-- Prove2me | Theorems.hex_33.hex_c6.Thm_GlobalTheory_CompanionTheory_GA_WhitU_dia_dg
-- name    : GlobalTheory.CompanionTheory.GA.WhitU.dia_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:38.086552+00:00
-- url     : https://prove2.me/theorems/33c67c14-cf7a-569f-8491-65c16f82d5c1
-- title:
--   Whit U: dia dg
-- statement:
--   The Whit U construction uses the dia dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerExpansionUnipotent.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerExpansionUnipotent.lean#L14-L17

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_62.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerExpansionUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GA GlobalTheory.CompanionTheory.GA.WhitU

theorem GlobalTheory.CompanionTheory.GA.WhitU.dia_dg (a : ℚˣ) : dia (dg a 1 1) = (dg (idl a) 1 1 : G3) := by sorry
