-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverProjection_isCovering
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:00:36.440155+00:00
-- url     : https://prove2.me/submissions/2ef6fb67-cde0-4e80-a633-a120edadb06a

import Mathlib.Combinatorics.Quiver.Covering
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover

set_option autoImplicit true
open CategoryTheory Quiver
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V] (root : V) :
    (graphCoverProjection root).IsCovering := by
  refine ⟨fun x => (graphCoverStarEquiv root x).bijective,
    fun x => (graphCoverCostarEquiv root x).bijective⟩
end FiniteGraphFreeGroup
