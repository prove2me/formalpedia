-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.mn_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:09:51.721979+00:00
-- url     : https://prove2.me/submissions/bea8a8c7-af5d-4a6d-9a20-5d6966834ec7

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {G : Type} [Group G]
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {S : Subgroup G} [Fintype (Quotient (QuotientGroup.rightRel S))] {E : Type} [AddCommGroup E]
    [Module ℝ E] (e : Quotient (QuotientGroup.rightRel S) → E) : mn S e = ((S.index : ℝ))⁻¹ • ∑ c, e c := by
  rw [mn, finsum_eq_sum_of_fintype]
end PositivityTheory.KB.JoinReconstruction
