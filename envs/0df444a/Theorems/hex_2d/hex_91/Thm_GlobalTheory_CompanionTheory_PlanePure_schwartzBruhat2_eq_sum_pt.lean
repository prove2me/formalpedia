-- Prove2me | Theorems.hex_2d.hex_91.Thm_GlobalTheory_CompanionTheory_PlanePure_schwartzBruhat2_eq_sum_pt
-- name    : GlobalTheory.CompanionTheory.PlanePure.schwartzBruhat2_eq_sum_pt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:01.413486+00:00
-- url     : https://prove2.me/theorems/2d91b563-dc63-5e95-a22e-dbc3715e2dda
-- title:
--   Plane Pure: schwartz Bruhat2 eq sum pt
-- statement:
--   The Plane Pure construction uses the schwartz Bruhat2 eq sum pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerPureTensorFormula.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerPureTensorFormula.lean#L10-L41

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlanePure

theorem GlobalTheory.CompanionTheory.PlanePure.schwartzBruhat2_eq_sum_pt : Ad3.SchwartzSpaceL2.SPure := by sorry
