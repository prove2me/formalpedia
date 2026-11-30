-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_one_eq_sum_perm__c53f29ca054a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:24.805434+00:00
-- url     : https://prove2.me/submissions/9776bff7-64ff-42c2-8d09-c0fe43232884

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_ab.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorBicommutantSpan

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
open WeightOneEmbedding
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : (1 : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) = ∑ w, perm' 1 w := by
  ext I J
  rw [Matrix.sum_apply, Finset.sum_eq_single (fun i => (I i).1)]
  · simp only [perm', of_apply, Equiv.Perm.coe_one, Function.comp_id, one_apply]
    by_cases h : I = J
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro w _ hw
    simp only [perm', of_apply]
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hw (funext fun i => (h i).symm)
  · simp
end PositivityTheory.KB.BlockInvariants
