-- Prove2me | Theorems.hex_27.hex_2b.Thm_GlobalTheory_CompanionTheory_Rgads_absNorm_eq_primesEquiv
-- name    : GlobalTheory.CompanionTheory.Rgads.absNorm_eq_primesEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:05.821419+00:00
-- url     : https://prove2.me/theorems/272b35bd-0174-542f-a3fc-7e11b98894e7
-- title:
--   Rgads: abs Norm eq primes Equiv
-- statement:
--   The Rgads construction uses the abs Norm eq primes Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormEqPrimesEquiv.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsNormEqPrimesEquiv.lean#L10-L19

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

theorem GlobalTheory.CompanionTheory.Rgads.absNorm_eq_primesEquiv (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm p.asIdeal = (Rat.HeightOneSpectrum.primesEquiv p : ℕ) := by sorry
