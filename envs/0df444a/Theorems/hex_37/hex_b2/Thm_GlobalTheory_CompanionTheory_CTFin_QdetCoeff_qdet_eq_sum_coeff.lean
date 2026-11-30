-- Prove2me | Theorems.hex_37.hex_b2.Thm_GlobalTheory_CompanionTheory_CTFin_QdetCoeff_qdet_eq_sum_coeff
-- name    : GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdet_eq_sum_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:15:16.946355+00:00
-- url     : https://prove2.me/theorems/37b20e69-2561-59e2-9549-cf213647c0db
-- title:
--   Qdet Coeff: qdet eq sum coeff
-- statement:
--   The Qdet Coeff construction uses the qdet eq sum coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuantumDeterminantPolynomialCoefficients.lean#L36-L40

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdet_eq_sum_coeff {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) (E : Fin n → Fin n → A) (w : ℂ) :
    Formalism.REAL.qdet E w = ∑ j ∈ Finset.range (n + 1), w ^ j • (qdetPoly E).coeff j := by sorry
