-- Prove2me | Theorems.hex_0c.hex_42.Thm_DecompCommonAgency_proposition_2
-- name    : DecompCommonAgency.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:41.715272+00:00
-- url     : https://prove2.me/theorems/0c42da11-6daa-5e77-ad09-8902048e8feb
-- title:
--   Proposition 2 -- characterization of induced PBE
-- statement:
--   Under non-indifference, a PBE is induced by the decomposition programs if and only if every item of every equilibrium menu is chosen at some type.
--   Differences from the source:
--   - encoding: the source writes coordinate restriction of the equilibrium strategy -> Lean witnesses a type at which the strategy is the Dirac mass at a profile with that coordinate; reason: non-indifference makes equilibrium behavior pure, so this is the source condition in lottery notation.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 2 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 2, p. 12 (PDF 14)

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

theorem proposition_2 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O)
    (hni : NonIndifference m) (hpbe : IsPBE m M σ) :
    IsInducedPBE m M σ ↔ EveryItemChosen M σ := by sorry

end DecompCommonAgency
