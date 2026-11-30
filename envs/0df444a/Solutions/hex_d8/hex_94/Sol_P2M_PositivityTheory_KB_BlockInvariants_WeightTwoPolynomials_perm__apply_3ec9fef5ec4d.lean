-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:01:26.701058+00:00
-- url     : https://prove2.me/submissions/7acc8ba8-64c5-476c-b642-fc3ad1b42d56

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (σ : Equiv.Perm (Fin q)) (w : Fin q → W) (I J : Fin q → Ix W m) :
    perm' σ w I J = if (∀ i, (I i).1 = w i) ∧ J = I ∘ σ then 1 else 0 := rfl
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
