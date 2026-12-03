-- Prove2me | Theorems.hex_3e.hex_29.Thm_GlobalTheory_CompanionTheory_CTFin_QdetCoeff_qdetPoly_coeff_top
-- name    : GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdetPoly_coeff_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:15:17.168946+00:00
-- url     : https://prove2.me/theorems/3e29555e-2d71-5a9b-b056-82d010bf6536
-- title:
--   Qdet Coeff: qdet Poly coeff top
-- statement:
--   The Qdet Coeff construction uses the qdet Poly coeff top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L43-L45

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.QdetCoeff
open Polynomial GroundTheory.BlockD.FourierDecayAlt.GaugeExists

theorem GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdetPoly_coeff_top {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) (E : Fin n → Fin n → A) :
    (qdetPoly E).coeff n = 1 := by sorry
