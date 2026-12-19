-- Prove2me | Theorems.hex_0a.hex_7a.Thm_DecompCommonAgency_corollary_1
-- name    : DecompCommonAgency.corollary_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:42.66423+00:00
-- url     : https://prove2.me/theorems/0a7a2c53-8013-52b3-a889-fa274ec357bd
-- title:
--   Corollary 1 -- non-indifference on the ranges yields a PBE
-- statement:
--   Mutually P1-optimal mechanisms whose distinct range profiles give distinct agent utilities admit a PBE with those ranges.
--   Differences from the source:
--   - encoding: source maxima are informal -> maximizers are witnessed and menus are nonempty; reason: avoids empty argmax clauses.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the corollary uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Corollary 1, p. 11 (PDF 13)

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

theorem corollary_1 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hni : RangeNonIndifference m φ) :
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
