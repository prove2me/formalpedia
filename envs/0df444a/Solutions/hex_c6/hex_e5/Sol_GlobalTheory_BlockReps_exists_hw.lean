-- Prove2me | solution 1 for GlobalTheory.BlockReps.exists_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:39.584126+00:00
-- url     : https://prove2.me/submissions/aaa73270-b972-4f88-9858-345950a316f7

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_03.hex_c8.Thm_GlobalTheory_BlockReps_stable_bot
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_BlockReps_le_of_hw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) {W : Submodule ℂ V} [FiniteDimensional ℂ W] (hW : KStable act W)
    (hd : ∀ v ∈ W, v ∈ ⨆ μ, wtSub act μ) (h : W ≠ ⊥) : ∃ μ v, v ∈ W ∧ IsHW act μ v := by
  by_contra hn
  push Not at hn
  exact h (le_bot_iff.1 (le_of_hw hL hW hd stable_bot fun μ v hv hh => (hn μ v hv hh).elim))
end GlobalTheory.BlockReps
