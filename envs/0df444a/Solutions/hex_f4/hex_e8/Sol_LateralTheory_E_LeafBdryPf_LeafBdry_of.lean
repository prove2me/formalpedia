-- Prove2me | solution 1 for LateralTheory.E.LeafBdryPf.LeafBdry_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:51:44.739772+00:00
-- url     : https://prove2.me/submissions/465624f7-f4d7-459a-8ddf-f2ca9c635ace

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_3e.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
import Theorems.hex_34.hex_16.Thm_LateralTheory_E_LeafBdryPf_dim_lt_of_closedEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Set Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafBdryPf
namespace LateralTheory.E.LeafBdryPf
theorem _root_.solution : LateralTheory.E.LeafGeoCut.LeafBdry := by
  intro Y B W p ι hι hirr hfin hne
  have : IsClosedImmersion (pullback.fst p ι) := inferInstance
  refine dim_lt_of_closedEmbedding _ (pullback.fst p ι).isClosedEmbedding hfin ?_
  rw [Scheme.Pullback.range_fst, ← preimage_compl]
  exact hne
end LateralTheory.E.LeafBdryPf
