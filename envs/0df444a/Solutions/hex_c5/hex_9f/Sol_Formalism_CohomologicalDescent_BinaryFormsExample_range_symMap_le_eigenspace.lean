-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.range_symMap_le_eigenspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:34:45.460053+00:00
-- url     : https://prove2.me/submissions/c998d265-e30b-46e7-8e90-7402e34b3cc2

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_02.hex_34.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_eigen_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {k V P R : Type} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (x : V) (hx : x ∈ LinearMap.range (S.mu n)) :
    x ∈ (∑ α : P, S.E (Sum.inl α) (Sum.inl α)).eigenspace ((Fintype.card P : k) * S.w - (n : k)) := by
  obtain ⟨z, rfl⟩ := hx
  rw [Module.End.mem_eigenspace_iff]
  exact depth_eigen_holds k V P R S n z
end Formalism.CohomologicalDescent.BinaryFormsExample
