-- Prove2me | Theorems.hex_31.hex_2c.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_Tl_comm
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.Tl_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:05:26.163693+00:00
-- url     : https://prove2.me/theorems/312c350d-1e8b-5c6b-88c4-f3df55cbe9c9
-- title:
--   HCD: Tl comm
-- statement:
--   The HCD construction uses the Tl comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L203-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L203-L212

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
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
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.Tl_comm (h : PairRel E1 E2) (l : Lt n) :
    adZ (ZZ lev E1 E2) (Tl E1 E2 l) =
      (((lev l.2.1.1 : ℕ) : ℂ) - ((lev l.2.1.2 : ℕ) : ℂ)) • Tl E1 E2 l := by sorry
