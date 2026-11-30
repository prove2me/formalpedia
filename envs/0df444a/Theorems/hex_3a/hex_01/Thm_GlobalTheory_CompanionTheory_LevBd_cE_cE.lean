-- Prove2me | Theorems.hex_3a.hex_01.Thm_GlobalTheory_CompanionTheory_LevBd_cE_cE
-- name    : GlobalTheory.CompanionTheory.LevBd.cE_cE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:55:14.033927+00:00
-- url     : https://prove2.me/theorems/3a01d92c-401a-5668-8433-62e5db9f43c1
-- title:
--   Lev Bd: c E c E
-- statement:
--   The Lev Bd construction uses the c E c E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L247-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L247-L254

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
import Theorems.hex_c2.hex_1a.Thm_Formalism_HN_DualPolygon_cE_cE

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

theorem GlobalTheory.CompanionTheory.LevBd.cE_cE (lev : Fin n → ℕ) (s : Bool) (a b : Fin n) (t : Bool) (c d : Fin n) :
    (cE lev s a b * cE lev t c d + cE lev t c d * cE lev s a b : Module.End ℂ (Cq n V)) = 0 := by sorry
