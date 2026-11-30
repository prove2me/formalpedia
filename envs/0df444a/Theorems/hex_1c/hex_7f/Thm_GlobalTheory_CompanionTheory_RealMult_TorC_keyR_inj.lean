-- Prove2me | Theorems.hex_1c.hex_7f.Thm_GlobalTheory_CompanionTheory_RealMult_TorC_keyR_inj
-- name    : GlobalTheory.CompanionTheory.RealMult.TorC.keyR_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:07:37.903136+00:00
-- url     : https://prove2.me/theorems/1c7f0a5c-70c8-599d-b765-a48b664207b3
-- title:
--   Tor C: key R inj
-- statement:
--   The Tor C construction uses the key R inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L145-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BracketWedgeFormula.lean#L145-L154

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_1c.hex_c0.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreApply
import Definitions.hex_7b.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketWedgeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.TorC
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.TorC.keyR_inj {i j : Ix n} (h : keyR i = keyR j) : i = j := by sorry
