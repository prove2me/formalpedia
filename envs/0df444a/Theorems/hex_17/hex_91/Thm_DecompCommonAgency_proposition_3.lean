-- Prove2me | Theorems.hex_17.hex_91.Thm_DecompCommonAgency_proposition_3
-- name    : DecompCommonAgency.proposition_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:10.762486+00:00
-- url     : https://prove2.me/theorems/1791c2b7-19e2-5ef5-a281-5ea8280addd1
-- title:
--   Proposition 3 -- Pareto comparisons for induced equilibria
-- statement:
--   All three conclusions of Proposition 3 hold: the singleton-type case, the two-principal type-independent-ideal case, and its non-indifference consequence.
--   Differences from the source:
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the Pareto statements use only expected and pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 3, pp. 13--14 (PDF 15--16)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem proposition_3 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) :
    (∀ e : Equilibrium m,
      Cardinal.mk T = 1 → ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
    (Cardinal.mk ι = 2 →
      (∃ i ideal, HasTypeIndependentUniqueIdeal m i ideal) →
      (∀ e : Equilibrium m, ParetoOptimalAmongInduced e → ParetoOptimal e) ∧
      (NonIndifference m → ∀ e : Equilibrium m,
        IsInducedMenuProfile m e.menus → ParetoOptimal e)) := by sorry

end DecompCommonAgency
