-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.cyc_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:21.34349+00:00
-- url     : https://prove2.me/submissions/ddfb8304-5942-4aaf-83bb-b1fb4942dc73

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
theorem _root_.solution {N q : ℕ} (σ : Equiv.Perm (Fin q)) (X Z : Fin q → Matrix (Fin N) (Fin N) ℂ) :
    ∑ a : Fin q → Fin N, ∏ i, (X i * Z i) (a i) (a (σ i)) =
      ∑ a : Fin q → Fin N, ∏ i, (Z (σ⁻¹ i) * X i) (a i) (a (σ i)) := by
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rw [mul_comm]
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun j => by simp)
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
