-- Prove2me | Theorems.hex_3e.hex_03.Thm_GlobalTheory_CompanionTheory_LevBd_aE_aE
-- name    : GlobalTheory.CompanionTheory.LevBd.aE_aE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:47.874645+00:00
-- url     : https://prove2.me/theorems/3e03e474-e6be-55ff-82af-3221375f1f7f
-- title:
--   Lev Bd: a E a E
-- statement:
--   The Lev Bd construction uses the a E a E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L238-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L238-L245

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevBd.aE_aE (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) (t : Bool) (c d : Fin n) :
    (aE lev s a b * aE lev t c d + aE lev t c d * aE lev s a b : Module.End ℂ (Cq n V)) = 0 := by sorry
