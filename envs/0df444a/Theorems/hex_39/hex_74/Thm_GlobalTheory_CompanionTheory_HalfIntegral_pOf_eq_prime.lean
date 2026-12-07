-- Prove2me | Theorems.hex_39.hex_74.Thm_GlobalTheory_CompanionTheory_HalfIntegral_pOf_eq_prime
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.pOf_eq_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:13.858549+00:00
-- url     : https://prove2.me/theorems/39742451-3826-500a-a84c-c7d6113f8fe0
-- title:
--   Half Integral: p Of eq prime
-- statement:
--   The Half Integral construction uses the p Of eq prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdUniformizerEqOne.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OrdUniformizerEqOne.lean#L17-L24

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar


set_option autoImplicit false
open Ad3 Ad3.S
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)
open GroundTheory.Global.RationalSymbol (prime)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral

theorem GlobalTheory.CompanionTheory.HalfIntegral.pOf_eq_prime (v : Pl) : pOf v = prime v := by sorry
