-- Prove2me | Theorems.hex_00.hex_e3.Thm_MixedEFM_proposition_4_12
-- name    : MixedEFM.proposition_4_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T17:03:30.238133+00:00
-- url     : https://prove2.me/theorems/00e30fcd-42ca-5baf-9488-9a29423a0025
-- title:
--   Proposition 4.12 — Algorithm 5 returns EF1 and envy-freeable
-- statement:
--   For pairwise-disjoint meta-goods and subjective singleton goods that partition all items, every Algorithm 5 execution is EF1 and envy-freeable. On binary codes of rational instances with at least one agent and of such an input, a uniform polynomial-time function returns the allocation of some Algorithm 5 execution.
--
--   Differences from the source:
--   - reading: X union the displayed meta-goods equals M → the inputs are pairwise disjoint and cover M; reason: the algorithm is applied only to partitions and splitting preserves that invariant.
--   - encoding: Algorithm 5 finds the allocation in polynomial time → a total CookPvsNP.PolyTimeComputable function on canonical binary codes whose value encodes the allocation of an Algorithm 5 execution; reason: explicit machine model and coding of one fixed resolution of the free choices.
-- source:
--   arXiv:2511.04891v2, Proposition 4.12, p. 22

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

namespace MixedEFM

/-- Proposition 4.12 (arXiv:2511.04891v2, p.22), reading the displayed input as the
partition on which Algorithm 5 is used. -/
theorem proposition_4_12 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item)
      (B : Finset (Finset Item)) (X : Finset Item) (A : Allocation Agent Item),
      blocksDisjoint B → Disjoint (B.biUnion id) X → covers B X →
      (∀ S ∈ B, Bundles.IsMetaGood I S) →
      (∀ g ∈ X, I.IsSubjectiveGood g) →
      Algorithm5Output I B X A → Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, 0 < I.n → ∀ B : Finset (Finset (Fin I.m)), ∀ X : Finset (Fin I.m),
      ∃ A : Allocation (Fin I.n) (Fin I.m),
        f (I.code ++ encBlocks B ++ encItemSet X) = RatInstance.allocationCode A ∧
        (blocksDisjoint B → Disjoint (B.biUnion id) X → covers B X →
          (∀ S ∈ B, Bundles.IsMetaGood I.toModel S) →
          (∀ g ∈ X, I.toModel.IsSubjectiveGood g) →
          Algorithm5Output I.toModel B X A) := by sorry

end MixedEFM
