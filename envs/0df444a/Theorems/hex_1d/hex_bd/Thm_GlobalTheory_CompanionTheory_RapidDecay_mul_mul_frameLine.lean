-- Prove2me | Theorems.hex_1d.hex_bd.Thm_GlobalTheory_CompanionTheory_RapidDecay_mul_mul_frameLine
-- name    : GlobalTheory.CompanionTheory.RapidDecay.mul_mul_frameLine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:24:45.59765+00:00
-- url     : https://prove2.me/theorems/1dbdfd7c-bc13-530f-b504-4ed0d8f4b31e
-- title:
--   Rapid Decay: mul mul frame Line
-- statement:
--   The Rapid Decay construction uses the mul mul frame Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicFrameBlockZero.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicFrameBlockZero.lean#L30-L38

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_e9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFrameIdem
import Definitions.hex_2d.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicFrameBlockZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RapidDecay

theorem GlobalTheory.CompanionTheory.RapidDecay.mul_mul_frameLine {n r : ℕ} {A G : Matrix (Fin n) (Fin n) ℂ} {P : Matrix (Fin n) (Fin r) ℂ}
    {B : Matrix (Fin r) (Fin r) ℂ} (hG : G * P = P * B) (Q : Matrix (Fin r) (Fin n) ℂ) (i : Fin r)
    (h : A * P * B * single i i (1 : ℂ) = 0) :
    A * G * (P * single i i (1 : ℂ) * Q) = 0 := by sorry
