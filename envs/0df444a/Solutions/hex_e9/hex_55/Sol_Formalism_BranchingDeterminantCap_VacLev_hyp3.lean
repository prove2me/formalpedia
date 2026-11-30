-- Prove2me | solution 1 for Formalism.BranchingDeterminantCap.VacLev.hyp3
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:32:29.86658+00:00
-- url     : https://prove2.me/submissions/f97a2e57-0d0b-498c-b488-d10450071656

import Definitions.hex_9d.hex_33.Def_Formalism_BranchSandwichDivisors_DualLevelType
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_b5.hex_e2.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_TransferMean
import Definitions.hex_5d.hex_7f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_StepDiii
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_9b.hex_38.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_GoodDual
import Definitions.hex_65.hex_4d.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_GlobalBoundRefinements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
open Formalism.BranchingDeterminantCap.VacLev
namespace Formalism.BranchingDeterminantCap.VacLev
theorem _root_.solution : ∀ a ∈ A, ((2 : ℕ) : ℤ) • e0 a ∈ A := by
  rintro ⟨x, y⟩ ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  simp only [] at hm hn
  have : ((2 : ℕ) : ℤ) • e0 (x, y) = (x + y, x + y) := by
    simp [io, e0]
  rw [this]
  refine ⟨⟨m + n, ?_⟩, ⟨m + n, ?_⟩⟩ <;> simp [← hm, ← hn]
end Formalism.BranchingDeterminantCap.VacLev
