-- Prove2me | Theorems.hex_0a.hex_a5.Thm_GlobalTheory_CompanionTheory_Rgads_e1b
-- name    : GlobalTheory.CompanionTheory.Rgads.e1b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:53.300731+00:00
-- url     : https://prove2.me/theorems/0aa526f2-7aa5-52df-99ce-8052064193c2
-- title:
--   Rgads: e1b
-- statement:
--   The Rgads construction uses the e1b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormEqPrimesEquiv.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormEqPrimesEquiv.lean#L21-L25

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormEqPrimesEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.LocalField GroundTheory.Global
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rgads

theorem GlobalTheory.CompanionTheory.Rgads.e1b : faceMap_comp_succAbove_castSucc := by sorry
