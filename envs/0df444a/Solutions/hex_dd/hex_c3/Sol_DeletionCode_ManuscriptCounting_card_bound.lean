-- Prove2me | solution 1 for DeletionCode.ManuscriptCounting.card_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:24:52.990874+00:00
-- url     : https://prove2.me/submissions/7e00af20-2cf2-4478-8511-a8dc0192c8ed

import Definitions.hex_a7.hex_d9.Def_DeletionCode_CountingLemma
import Definitions.hex_c8.hex_17.Def_DeletionCode_CatalogueBridge
import Definitions.hex_a1.hex_17.Def_DeletionCode_CanonicalIndex
import Definitions.hex_96.hex_6b.Def_DeletionCode_ManuscriptCounting
import Theorems.hex_f7.hex_a7.Thm_DeletionCode_ManuscriptCounting_inclusion_injective
import Theorems.hex_85.hex_fc.Thm_DeletionCode_ManuscriptCounting_generatingSet_finite
import Theorems.hex_e1.hex_54.Thm_DeletionCode_CountingLemma_counting_generating_sets
import Theorems.hex_51.hex_85.Thm_DeletionCode_CountingLemma_generatingSet_finite


set_option autoImplicit true
open DeletionCode DeletionCode.ManuscriptCounting
open Windows HeaderRecovery CatalogueWords CatalogueBridge SignedSupport
open RuleReconstruction RuleSetGraph SignedRuleCount CountExponent CanonicalIndex
namespace DeletionCode.ManuscriptCounting
theorem _root_.solution (t : ℕ) (ht : 1 ≤ t) (x : Letters)
    (n k R c : ℕ) (hR : 1 ≤ R) (hx : KUnique x n k) :
    Nat.card {Q : RuleSet k // GeneratingSet t x n k R c Q} ≤
      n ^ c * (windowLength k * R) ^ (exponent t * R) := by
  let : Finite {Q : RuleSet k //
      CountingLemma.GeneratingSet x n k (2 * t * R) R c (group t R) Q} :=
    CountingLemma.generatingSet_finite x n k (2 * t * R) R c (group t R)
      (by nlinarith) hx
  exact (Nat.card_le_card_of_injective (inclusion t x n k R c)
    (inclusion_injective t x n k R c)).trans
    (CountingLemma.counting_generating_sets t ht x n k R c hR hx (group t R))
end DeletionCode.ManuscriptCounting
