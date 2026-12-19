-- Prove2me | Theorems.hex_07.hex_7e.Thm_DecompCommonAgency_proposition_1_v2
-- name    : DecompCommonAgency.proposition_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:59:20.388352+00:00
-- url     : https://prove2.me/theorems/077ede65-770b-5e0e-9ae6-65dc7d0ec274
-- title:
--   Proposition 1 -- decomposition yields a PBE
-- statement:
--   **Proposition 1.** Suppose the outcome spaces have closed and measurable points, and that the indirect utilities $v_i(o_i,t\mid\varphi^*_{-i})=\max_{o_{-i}\in\varphi^*_{-i}(T)}V(o_i,o_{-i},t)$ of Definition 2 are well-defined (the maximum is attained) for every principal $i$, every outcome $o_i\in O_i$ and every type $t$. If $\varphi^*=(\varphi^*_1,\dots,\varphi^*_n)$ is such that each $\varphi^*_i$ solves $(P1\text{-}\varphi^*_{-i})$ and $\varphi^*$ satisfies (UPR), then the range menus $(\varphi^*_1(T),\dots,\varphi^*_n(T))$ are the menus of a PBE: there is an agent strategy $\sigma$ such that the agent's maximum at the range menus is attained; $\sigma$ selects utility-maximizing lotteries at every menu profile at which the agent's maximum is attained; equilibrium payoffs are well-defined expectations; and no principal gains from a deviation to a menu at which the agent's maximum is attained and whose payoff is a well-defined expectation.
--
--   Differences from the source:
--   - encoding: informal expectations and maxima -> explicit integrability and attained-maximum guards; reason: this prevents vacuity in Lean.
--   - generalization: the setup assumes the agent utility is continuously differentiable in type -> Lean permits arbitrary type-dependent utility; reason: Proposition 1 uses only pointwise utility comparisons, so every source instance specializes.
--   - reading: "whenever I use max, I implicitly assume that it is well-defined" (footnote 3) -> the agent's behaviour is constrained, and deviations are tested, only at menu profiles where the agent's maximum is attained (IsPBE_v2), and the indirect utilities against the rival range menus are assumed to exist for all outcomes and types; reason: in the superseded statement the agent had to choose a maximizer at every menu, including menus with no maximizer (e.g. a half-open interval with increasing utility), which made the conclusion unsatisfiable; and without attained indirect utilities the direct mechanism induced by a deviation need not be feasible in (P1).
--   - reading: a deviation is unprofitable -> unprofitable whenever its payoff is a well-defined (integrable) expectation; reason: (P1) compares only direct mechanisms with integrable payoffs, and a deviation whose payoff is not an expectation has no value to compare.
--   - reading: "O_i is compact" -> points of O_i are closed (T1) and measurable; reason: with a non-T1 topology or a σ-algebra that does not separate points the support of a point mass is not the point, so a deterministic choice is not a lottery supported on maximizers.
--
--   **Formalization Note.** This statement supersedes `DecompCommonAgency.proposition_1`, which was disproved by an environment in which a menu without a utility-maximizing outcome is available (so that no agent strategy satisfies the old optimality condition at every menu).
-- source:
--   arXiv:2604.23971v1, Proposition 1, p. 8 (PDF 10)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_fa.hex_b7.Def_DecompCommonAgency_Model_v2

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

/-- **Proposition 1** (arXiv:2604.23971v1, p. 8): mechanisms `φ*` that mutually solve
`(P1-φ*_{-i})` and satisfy `(UPR)` are the menu ranges of a PBE.

**Formalization Note** The paper's convention that every displayed maximum is well-defined
(footnote 3) is made explicit: `hind` says that the indirect utilities `v_i(o_i, t | φ*_{-i})` of
Definition 2 exist for every outcome `o_i` and type `t`, and the equilibrium notion `IsPBE_v2`
restricts the agent's behaviour, and the principals' deviations, to menu profiles at which the
agent's maximum is attained and to deviations whose payoff is a genuine expectation. Outcome
spaces have closed and measurable points. This supersedes `DecompCommonAgency.proposition_1`. -/
theorem proposition_1_v2 {ι : Type uι} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [∀ i, T1Space (O i)] [∀ i, MeasurableSingletonClass (O i)]
    (m : Model ι T O) (φ : (i : ι) → T → O i)
    (hopt : MutuallyP1Optimal m φ) (hupr : UPR m φ)
    (hind : ∀ (i : ι) (oi : O i) (t : T), ∃ v : ℝ,
      IsIndirectValue m (rangeProfile m.type_nonempty φ) i oi t v) :
    ∃ σ : AgentStrategy ι T O, IsPBE_v2 m (rangeProfile m.type_nonempty φ) σ := by sorry

end DecompCommonAgency
