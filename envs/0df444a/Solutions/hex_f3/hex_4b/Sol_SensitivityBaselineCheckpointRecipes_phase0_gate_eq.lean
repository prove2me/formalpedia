-- Prove2me | solution 1 for SensitivityBaselineCheckpointRecipes.phase0_gate_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:02:44.059798+00:00
-- url     : https://prove2.me/submissions/cccc530f-b836-46fb-83ab-117410234731

import Definitions.hex_ac.hex_13.Def_Sensitivity214439_Phase0_Solutions_BaselineLossData
import Definitions.hex_96.hex_bd.Def_Sensitivity214439_Phase0_Solutions_BaselineLossNumeric
import Definitions.hex_69.hex_95.Def_Sensitivity214439_Phase0_Solutions_CheckpointRankMapConstruction
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Range
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityBaselineCheckpointRecipes
end SensitivityBaselineCheckpointRecipes
namespace SensitivityBaselineLossNumeric
end SensitivityBaselineLossNumeric
namespace SensitivityBaselineSourceCover
end SensitivityBaselineSourceCover
namespace SensitivityLocalNumericGateBridge
end SensitivityLocalNumericGateBridge
namespace SensitivityRankMapCheckpoint
end SensitivityRankMapCheckpoint
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


open SensitivityBaselineCheckpointRecipes
open SensitivityRankMapCheckpoint SensitivityRankedConstruction
open SensitivityBaselineLossNumeric SensitivityBaselineSourceCover
open SensitivityLocalNumericGateBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 0


theorem _root_.solution {V I Color : Type} (row : RowFamily I Color 12)
    (guards : GuardFamily V Unit) :
    gateRow row guards (unaryRecipe phase0.soft phase0.hard phase0.allowance phase0.lo) = gateRow row guards phase0Recipe  := by
  have hs : phase0.soft = phase0Soft := by
    funext j; revert j; decide
  have hh : phase0.hard = phase0Hard := by
    funext j; revert j; decide
  have ha : phase0.allowance = phase0Allowance := by
    funext j; revert j; decide
  have ht : ∀ j : Fin 12, ∀ f : Fin 8, f.val ≤ phase0Allowance j → phase0.lo j f.val = phase0Target j f.val := by
    decide +kernel
  have hb : ∀ j : Fin 12, phase0Allowance j < 8 := by decide
  rw [hs, hh, ha]
  funext v j x
  apply propext
  unfold gateRow phase0Recipe unaryRecipe
  refine and_congr_right (fun h => and_congr_right (fun _ => ?_))
  have h8 : guardCount row guards v (phase0Soft j) x < 8 := lt_of_le_of_lt h (hb j)
  have := ht j ⟨_, h8⟩ h
  simp only at this ⊢
  rw [this]


