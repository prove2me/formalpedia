-- Prove2me | Theorems.hex_2b.hex_6a.Thm_DecompCommonAgency_proposition_1
-- name    : DecompCommonAgency.proposition_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:44.608351+00:00
-- url     : https://prove2.me/theorems/2b6a700b-afc6-5c3b-8a05-34bddbf78e11
-- title:
--   Proposition 1 -- decomposition yields a PBE
-- statement:
--   Mutually `(P1-phi*_{-i})`-optimal mechanisms satisfying `(UPR)` are the menu ranges of a PBE.
--   Differences from the source:
--   - encoding: informal expectations and maxima -> explicit integrability and attained-maximum guards; reason: this prevents vacuity in Lean.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 1 uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, Proposition 1, p. 8 (PDF 10)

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

theorem proposition_1 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hupr : UPR m φ) :
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
