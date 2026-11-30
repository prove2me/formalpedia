-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.discriminant_ne_zero_of_residue_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:49:50.987424+00:00
-- url     : https://prove2.me/submissions/70e5004a-7610-4ea4-9bfe-7eaa251253ff

import Definitions.hex_8c.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_Coarse
import Definitions.hex_c3.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscriminantNeZeroOfResidueNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (h : DiscriminantNonzeroModUniformiser) : DiscriminantNeZero := by
  intro p n' r K _ _ _ X O _ _ _ hX h0
  exact h p n' r K X O hX (by rw [h0, map_zero])
end Formalism.MainNotions.SelectionLemmas.Pf
