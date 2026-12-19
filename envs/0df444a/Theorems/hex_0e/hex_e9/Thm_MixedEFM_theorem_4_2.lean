-- Prove2me | Theorems.hex_0e.hex_e9.Thm_MixedEFM_theorem_4_2
-- name    : MixedEFM.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:27.880188+00:00
-- url     : https://prove2.me/theorems/0ee96254-9f71-5285-a2b1-8013d108ba26
-- title:
--   Theorem 4.2 — EF1 and envy-freeable allocations exist and are polynomial-time computable
-- statement:
--   Every finite additive instance with arbitrary real item values and at least one agent has a complete allocation that is simultaneously EF1 and envy-freeable. On canonical binary codes of rational instances with at least one agent, a uniform polynomial-time function computes such an allocation.
--
--   Differences from the source:
--   - encoding: polynomial-time computation for rational utilities → a total CookPvsNP.PolyTimeComputable function on canonical binary codes, required correct on instances with at least one agent; reason: explicit machine model and input/output coding; the paper has n ≥ 1 agents.
-- source:
--   arXiv:2511.04891v2, Theorem 4.2, p. 12

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

/-- Theorem 4.2 (arXiv:2511.04891v2, p.12): existence for arbitrary real additive
utilities and uniform polynomial-time computation for binary rational inputs. -/
theorem theorem_4_2 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item),
      ∃ A : Allocation Agent Item, Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    RatInstance.HasPolytimeSelector (fun I A =>
      Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A) := by sorry

end MixedEFM
