-- Prove2me | Theorems.hex_45.hex_46.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_diagonal_mul_diagonal_alt
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.diagonal_mul_diagonal_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:47.229326+00:00
-- url     : https://prove2.me/theorems/45462bef-d2ce-56f5-8d79-61abcf072fd7
-- title:
--   Rankin Torus Vanishing: diagonal mul diagonal alt
-- statement:
--   The Rankin Torus Vanishing construction uses the diagonal mul diagonal alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L24-L28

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
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.diagonal_mul_diagonal_alt (a b c d : Rˣ) :
    (dg2 a b * dg2 c d : GL (Fin 2) R) = dg2 (a * c) (b * d) := by sorry
