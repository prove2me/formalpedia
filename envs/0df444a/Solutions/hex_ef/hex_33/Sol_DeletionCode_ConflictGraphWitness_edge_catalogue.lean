-- Prove2me | solution 1 for DeletionCode.ConflictGraphWitness.edge_catalogue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:43:51.259673+00:00
-- url     : https://prove2.me/submissions/7edc9958-da32-4918-9256-24bdaee48f21

import Definitions.hex_99.hex_14.Def_DeletionCode_FiniteConflictGraph
import Definitions.hex_d1.hex_80.Def_DeletionCode_WordGraphWitness
import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
import Theorems.hex_9b.hex_7d.Thm_DeletionCode_FiniteConflictGraph_edge_separated_trace
import Theorems.hex_60.hex_cc.Thm_DeletionCode_FiniteConflictGraph_vertex_unique


set_option autoImplicit true
open DeletionCode DeletionCode.ConflictGraphWitness
open Windows HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph
open ConnectedBlocks AlignmentTrace WitnessCases
namespace DeletionCode.ConflictGraphWitness
theorem _root_.solution {t k n Q : ℕ} {H : Spectrum k →+ UnitAddCircle}
    (hcoverage : SeparatedCoverage t k n)
    {x y : Vertex (n := n) t Q H} (hxy : (graph t Q H).Adj x y) :
    CatalogueRule t k (spectrum k y.val - spectrum k x.val) := by
  obtain ⟨trace, hs, ht, hd, hi, hsep⟩ := FiniteConflictGraph.edge_separated_trace hxy
  exact hcoverage x.val y.val (FiniteConflictGraph.vertex_unique x) trace hs ht hd hi hsep
end DeletionCode.ConflictGraphWitness
