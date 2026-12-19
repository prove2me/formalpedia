-- Prove2me | Theorems.hex_11.hex_8a.Thm_MixedEFM_proposition_4_9
-- name    : MixedEFM.proposition_4_9
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-18T17:05:00.850421+00:00
-- url     : https://prove2.me/theorems/118aebec-d6f5-5f07-b066-c1eb936defb8
-- title:
--   Proposition 4.9 — Case I returns EF1 and envy-freeable in polynomial time
-- statement:
--   If Algorithm 2 leaves at least as many chores as agents, every execution of Algorithm 4 returns an allocation that is EF1 and envy-freeable (complete, since every item is placed). On canonical binary codes of rational instances with at least one agent and of an Algorithm 2 state, a uniform polynomial-time function returns the allocation of some execution of Algorithm 4 whenever the state is a Case-I output of Algorithm 2.
--
--   Differences from the source:
--   - encoding: Algorithm 4 runs in polynomial time for rational utilities → a total CookPvsNP.PolyTimeComputable function on canonical binary codes of the instance and Algorithm 2 output whose value encodes the allocation of an Algorithm 4 execution; reason: explicit machine model and coding of one fixed resolution of the free choices.
-- source:
--   arXiv:2511.04891v2, Proposition 4.9, p. 19

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

namespace MixedEFM

/-- Proposition 4.9 (arXiv:2511.04891v2, p.19): every Case-I execution of Algorithm 4
returns an EF1 and envy-freeable complete allocation; on binary rational inputs one fixed
resolution of Algorithm 4 (the output of an execution) is computable in polynomial time. -/
theorem proposition_4_9 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item) (input : BundleState Item)
      (A : Allocation Agent Item), Algorithm2Output I input →
      Fintype.card Agent ≤ input.chores.card →
      Algorithm4Execution I input A →
      Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ I : RatInstance, 0 < I.n → ∀ input : BundleState (Fin I.m),
      ∃ A : Allocation (Fin I.n) (Fin I.m),
        f (I.code ++ bundleStateCode input) = RatInstance.allocationCode A ∧
        (Algorithm2Output I.toModel input → Fintype.card (Fin I.n) ≤ input.chores.card →
          Nonempty (Algorithm4Execution I.toModel input A)) := by sorry

end MixedEFM
