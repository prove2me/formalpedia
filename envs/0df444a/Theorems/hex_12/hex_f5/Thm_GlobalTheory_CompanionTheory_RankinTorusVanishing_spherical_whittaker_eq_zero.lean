-- Prove2me | Theorems.hex_12.hex_f5.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_spherical_whittaker_eq_zero
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.spherical_whittaker_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:19.997021+00:00
-- url     : https://prove2.me/theorems/12f5b30d-ef19-5fbc-9a2b-97ecfd51755b
-- title:
--   Rankin Torus Vanishing: spherical whittaker eq zero
-- statement:
--   The Rankin Torus Vanishing construction uses the spherical whittaker eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L161-L169

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.spherical_whittaker_eq_zero : Ad3.R.C1 → Ad3.R.U0 := by sorry
