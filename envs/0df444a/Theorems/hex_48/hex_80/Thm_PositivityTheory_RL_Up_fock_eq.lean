-- Prove2me | Theorems.hex_48.hex_80.Thm_PositivityTheory_RL_Up_fock_eq
-- name    : PositivityTheory.RL.Up.fock_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:16.737756+00:00
-- url     : https://prove2.me/theorems/48800cfa-1254-51ea-8fb9-e944bf8cdc83
-- title:
--   Up: fock eq
-- statement:
--   The Up construction uses the fock eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L152-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/GaussianSeminormBounds/RealSeminormFiltration/RLLieH.lean#L152-L215

import Mathlib
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_52.hex_55.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical Real
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift Complex MvPolynomial
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {P Q R S : ℕ}

theorem PositivityTheory.RL.Up.fock_eq {Y : Mat R S} (hY : Y ∈ upq R S) :
    (8 * π * I : ℂ)⁻¹ • ∑ j : Ln P Q R S × Bool, (heisOp (cu Y j) * heisOp (cv j) + heisOp (cv j) * heisOp (cu Y j)) =
      fockAct2 P Q R S Y := by sorry
