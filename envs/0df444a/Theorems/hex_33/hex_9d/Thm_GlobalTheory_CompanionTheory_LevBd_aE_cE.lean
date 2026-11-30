-- Prove2me | Theorems.hex_33.hex_9d.Thm_GlobalTheory_CompanionTheory_LevBd_aE_cE
-- name    : GlobalTheory.CompanionTheory.LevBd.aE_cE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:55.541345+00:00
-- url     : https://prove2.me/theorems/339d8741-2ba8-5d99-a06e-d9b683093c88
-- title:
--   Lev Bd: a E c E
-- statement:
--   The Lev Bd construction uses the a E c E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L256-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L256-L279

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

theorem GlobalTheory.CompanionTheory.LevBd.aE_cE (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) (t : Bool) (c d : Fin n) :
    (aE lev s a b * cE lev t c d + cE lev t c d * aE lev s a b : Module.End ℂ (Cq n V)) =
      if s = t ∧ a = c ∧ b = d ∧ Sx lev a b then 1 else 0 := by sorry
