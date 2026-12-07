-- Prove2me | Theorems.hex_16.hex_ad.Thm_GlobalTheory_CompanionTheory_HalfWt_strip_integral
-- name    : GlobalTheory.CompanionTheory.HalfWt.strip_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:45.486483+00:00
-- url     : https://prove2.me/theorems/16add60b-669f-50c1-82ab-d20cb94a592d
-- title:
--   Half Wt: strip integral
-- statement:
--   The Half Wt construction uses the strip integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L272-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L272-L424

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_a1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StripTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex Set
open scoped ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWt

theorem GlobalTheory.CompanionTheory.HalfWt.strip_integral : B1 → B2 → HorizontalIntegralTwisted → U2 := by sorry
