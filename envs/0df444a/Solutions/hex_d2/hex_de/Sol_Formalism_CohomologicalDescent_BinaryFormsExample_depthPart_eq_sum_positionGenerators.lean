-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depthPart_eq_sum_positionGenerators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:58.262527+00:00
-- url     : https://prove2.me/submissions/e8e846db-4839-4035-8764-270ed730e606

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P]
    (EM : R → R → Module.End k M) (n j : ℕ) (hj : j ≤ n) (b b' : R) :
    (Dpart k EM j b b' : Module.End k (Tens R P M n)) = ∑ i ∈ Finset.range (j + 1), factorGenerator k EM n i b b' := by
  rw [Finset.sum_range_succ', Dpart, add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  refine Finset.sum_nbij (fun s => s.val) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_range.2 (Finset.mem_filter.1 ha).2
  · intro a _ b _ hab; exact Fin.ext hab
  · intro a ha
    have ha' : a < j := by simpa using ha
    exact ⟨⟨a, by omega⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩), rfl⟩
  · intro a _; simp only [factorGenerator, dif_pos a.2, Fin.eta]
end Formalism.CohomologicalDescent.BinaryFormsExample
