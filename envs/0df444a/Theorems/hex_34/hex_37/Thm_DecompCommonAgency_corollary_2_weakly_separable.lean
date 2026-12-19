-- Prove2me | Theorems.hex_34.hex_37.Thm_DecompCommonAgency_corollary_2_weakly_separable
-- name    : DecompCommonAgency.corollary_2_weakly_separable
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:10.192392+00:00
-- url     : https://prove2.me/theorems/34378c62-33e1-58be-b55a-4a4ebb722c40
-- title:
--   Corollary 2 -- weakly separable strengthening
-- statement:
--   The same existence conclusion holds under the paper's weak separability condition.
--   Differences from the source:
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: the strengthening uses only pointwise utility comparisons, so every source instance specializes.
-- source:
--   arXiv:2604.23971v1, weak-separability strengthening of Corollary 2, p. 12 (PDF 14)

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

theorem corollary_2_weakly_separable
    {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hsep : WeaklySeparable m) (hopt : MutuallyP1Optimal m φ) :
    ∃ σ : AgentStrategy ι T O, IsPBE m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
