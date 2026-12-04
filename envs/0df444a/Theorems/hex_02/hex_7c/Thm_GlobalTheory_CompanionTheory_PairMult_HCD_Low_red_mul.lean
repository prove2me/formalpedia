-- Prove2me | Theorems.hex_02.hex_7c.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Low_red_mul
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.Low.red_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:01.785589+00:00
-- url     : https://prove2.me/theorems/027c8bc6-73e2-5e5d-8ef8-4c23ce19acd7
-- title:
--   Low: red mul
-- statement:
--   The Low construction uses the red mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L358-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L358-L386

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {lev : Fin n → ℕ}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.Low.red_mul (hm : Monotone lev) {u : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (hu : Low lev u) :
    ∀ p : Bool × Fin n × Fin n, Red lev (u * FreeAlgebra.ι ℂ p) := by sorry
