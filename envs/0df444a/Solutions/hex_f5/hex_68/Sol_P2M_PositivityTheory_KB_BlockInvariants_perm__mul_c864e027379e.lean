-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_perm__mul_c864e027379e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:27.060167+00:00
-- url     : https://prove2.me/submissions/039adbfe-172d-4851-b152-2ce18c8fb4a9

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
theorem _root_.solution (σ τ : Equiv.Perm (Fin q)) (w v : Fin q → W) :
    (perm' (m := m) σ w) * perm' τ v = if v = w ∘ σ then perm' (σ * τ) w else 0 := by
  ext I K
  rw [mul_apply, Finset.sum_eq_single (I ∘ σ)]
  · simp only [perm', of_apply, Equiv.Perm.coe_mul]
    by_cases hv : v = w ∘ σ
    · subst hv
      rw [if_pos rfl, of_apply]
      by_cases hI : ∀ i, (I i).1 = w i
      · simp [hI, Function.comp_assoc]
      · simp [hI]
    · rw [if_neg hv, Matrix.zero_apply]
      by_cases hI : ∀ i, (I i).1 = w i
      · have : ¬ ∀ i, ((I ∘ σ) i).1 = v i := fun h => hv (funext fun i => by
          rw [← h i]; exact hI (σ i))
        simp only [this, false_and, if_false, mul_zero]
      · simp [hI]
  · intro J _ hJ
    simp only [perm', of_apply]
    rw [if_neg (fun h => hJ h.2), zero_mul]
  · simp
end PositivityTheory.KB.BlockInvariants
