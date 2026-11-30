-- Prove2me | Theorems.hex_0c.hex_85.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_muQ_gap
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.muQ_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:00.79749+00:00
-- url     : https://prove2.me/theorems/0c8501c6-e37c-555a-a64d-91b74d20bd2e
-- title:
--   Cone Second Weights: mu Q gap
-- statement:
--   The Cone Second Weights construction uses the mu Q gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L208-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L208-L227

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.muQ_gap {lam : Fin n → ℤ} (hlam : Antitone lam) {lev : Fin n → ℕ} (hlev : IsLev lam lev)
    {a b : Fin n} (h : lev a < lev b) : 0 < muQ lam lev a - muQ lam lev b := by sorry
