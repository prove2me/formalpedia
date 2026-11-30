-- Prove2me | solution 1 for DeletionCode.VerifiedConflictGraphWitness.edge_surviving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:17:02.481605+00:00
-- url     : https://prove2.me/submissions/f39d83db-ba0d-43b2-81e4-094b098a708c

import Definitions.hex_a8.hex_09.Def_DeletionCode_ConflictGraphWitness
import Definitions.hex_94.hex_d2.Def_DeletionCode_BubbleCatalogue
import Definitions.hex_6d.hex_56.Def_DeletionCode_SeparatedTraceCoverage
import Definitions.hex_e1.hex_48.Def_DeletionCode_VerifiedConflictGraphWitness
import Theorems.hex_97.hex_f4.Thm_DeletionCode_VerifiedConflictGraphWitness_separated_coverage
import Theorems.hex_63.hex_4c.Thm_DeletionCode_ConflictGraphWitness_edge_surviving


set_option autoImplicit true
open DeletionCode DeletionCode.VerifiedConflictGraphWitness
open Windows HeaderRecovery CatalogueWords AlignmentTrace
open ConflictGraphWitness SignedSupport SignedRuleCount RuleSetGraph WitnessCases
namespace DeletionCode.VerifiedConflictGraphWitness
theorem _root_.solution {t k n Q : ℕ} {H : Spectrum k →+ UnitAddCircle}
    (hQ : 2 ≤ Q) {x y : Vertex (n := n) t Q H} (hxy : (graph t Q H).Adj x y) :
    spectrum k y.val - spectrum k x.val ∈ surviving t Q H :=
  ConflictGraphWitness.edge_surviving hQ (separated_coverage t k n) hxy
end DeletionCode.VerifiedConflictGraphWitness
