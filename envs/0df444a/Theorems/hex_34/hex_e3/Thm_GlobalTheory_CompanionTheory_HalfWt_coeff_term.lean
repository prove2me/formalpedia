-- Prove2me | Theorems.hex_34.hex_e3.Thm_GlobalTheory_CompanionTheory_HalfWt_coeff_term
-- name    : GlobalTheory.CompanionTheory.HalfWt.coeff_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:32.483226+00:00
-- url     : https://prove2.me/theorems/34e334d1-1c41-5327-88f3-0085173acdb3
-- title:
--   Half Wt: coeff term
-- statement:
--   The Half Wt construction uses the coeff term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L236-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StripTransport.lean#L236-L270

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

theorem GlobalTheory.CompanionTheory.HalfWt.coeff_term (k M ν : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (a : ℕ → ℂ) (ha0 : a 0 = 0) (s : ℂ) (n : ℕ) :
    Gamma (om k ν s - 1) * (2 * (ψ (n : ZMod M) * a (n ^ 2)) * (n : ℂ) ^ ν) /
        (((4 * π * (n : ℝ) ^ 2 : ℝ)) : ℂ) ^ (om k ν s - 1) =
      2 * Gamma (om k ν s - 1) * (4 * π : ℂ) ^ (1 - om k ν s) *
        LSeries.term (fun n => ψ n * a (n ^ 2)) (s + k - 1) n := by sorry
