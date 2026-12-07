-- Prove2me | Theorems.hex_00.hex_3f.Thm_GlobalTheory_CompanionTheory_RealTh_exp_combine
-- name    : GlobalTheory.CompanionTheory.RealTh.exp_combine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:14:11.455485+00:00
-- url     : https://prove2.me/theorems/003f8669-d227-51e1-8752-8bfa6c24d4db
-- title:
--   Real Th: exp combine
-- statement:
--   The Real Th construction uses the exp combine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L274-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L274-L286

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh

theorem GlobalTheory.CompanionTheory.RealTh.exp_combine (a d c r : ℝ) (hc : c ≠ 0) (u : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I *
        (((a * Complex.normSq 1 + d * Complex.normSq u - 2 * (conj 1 * u).re) / c : ℝ) : ℂ)) *
      Complex.exp (-2 * Real.pi * ((Complex.normSq (u * r) : ℝ) : ℂ)) =
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / c)) *
      gE (gA c d r) (Complex.I * ((-(2 * Real.pi) / c : ℝ) : ℂ)) u := by sorry
