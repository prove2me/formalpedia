-- Prove2me | Theorems.hex_3f.hex_a8.Thm_KidneyCore_remark_2
-- name    : KidneyCore.remark_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:10.393372+00:00
-- url     : https://prove2.me/theorems/3fa87f0a-18e8-5ce2-baf2-9d8b396c87e0
-- title:
--   Remark 2 — quadratic strong-core supplementation versus donor-free weak core
-- statement:
--   For every positive $k$, the economy of Remark 2 exists: organization $A$ owns $k$ altruistic donors and no patient, each of $B_1,\dots,B_{k+1}$ owns $k$ donor-patient pairs, every altruist's donor is compatible with every patient, every donor is compatible with every altruist's dummy patient, and no two pairs are compatible ($k+2$ organizations, $k^2+2k$ vertices, any cycle bound). Every such economy has exact strong-core donor requirement $k^2$; it has a donor-free Pareto-optimal weak-core exchange, and indeed every maximum-cardinality donor-free exchange is Pareto optimal and in the weak core; and its compatibilities have the two-group description ($p_{ab}=p_{ba}=1$, $p_{aa}=0$, arcs into dummy patients deterministic).
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.10725v2, Remark 2

import Definitions.hex_dc.hex_04.Def_KidneyCore_ParetoOptimal
import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

/-- Remark 2, arXiv:2602.10725v2, p. 9: the displayed family exists; for it the exact strong-core
donor requirement is `k²`, every maximum-cardinality donor-free exchange is Pareto optimal and in
the weak core, and the compatibilities have the two-group description. -/
theorem remark_2 :
    ∀ k : ℕ, 1 ≤ k →
      (∃ E : Economy (Fin (k + 2)) (Fin (k ^ 2 + 2 * k)), IsRemarkTwoInstance k E) ∧
      ∀ E : Economy (Fin (k + 2)) (Fin (k ^ 2 + 2 * k)), IsRemarkTwoInstance k E →
        IsStrongDonorRequirement E (k ^ 2) ∧
        HasParetoSupplementedCoreAtMost E 0 ∧
        (∀ (A : Augmentation (D := Fin 0) E) (X : Exchange A.graph),
          (∀ Y : Exchange A.graph,
            ∑ i, augmentedUtility E A Y i ≤ ∑ i, augmentedUtility E A X i) →
          InSupplementedCore E A X ∧ ParetoOptimal E A X) ∧
        HasDeterministicTwoGroupRepresentation E := by sorry

end KidneyCore
