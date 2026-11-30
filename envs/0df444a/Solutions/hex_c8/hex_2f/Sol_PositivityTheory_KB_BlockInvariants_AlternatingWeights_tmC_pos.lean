-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:26:03.897165+00:00
-- url     : https://prove2.me/submissions/11ac0ee8-c747-4c45-aa63-4019a519a6ce

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {N q : ℕ} {σ : Equiv.Perm (Fin q)} {w : Fin q → InfinitePlace L}
    (hw : ∀ i, w (σ i) = w i) (Y : Fin q → HS L N) :
    tmC σ w Y = ∑ a : Fin q → Fin N, ∏ i, mat (Y i) (w i) (a i) (a (σ i)) := by
  rw [tmC, if_pos hw]
  simp [ent]
  rfl
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
