-- Prove2me | Theorems.hex_07.hex_de.Thm_DistPrefMarket_theorem_5
-- name    : DistPrefMarket.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:58.211789+00:00
-- url     : https://prove2.me/theorems/07de7f94-7823-533d-9341-571e5e700d52
-- title:
--   Theorem 5 — five-axiom characterization of distributional deferred acceptance
-- statement:
--   If every school's distributional preference has the upper-bound, maximizer, and coherence properties, a valid matching mechanism is non-wasteful, distributionally maximal, individually rational, strategy-proof, and free of justified envy if and only if every reported preference profile produces the deferred-acceptance outcome based on the schools' complete profile of distributional choice rules.
--
--   Differences from the source:
--   - encoding: equality to the DA mechanism is expressed by the operational DA outcome relation defined in the matching layer.
-- source:
--   arXiv:2602.08035v3, Theorem 5, p. 22, PDF 22

import Definitions.hex_a1.hex_95.Def_DistPrefMarket_Matching

namespace DistPrefMarket

/-- Theorem 5 (arXiv:2602.08035v3, p. 22): when every school's distributional preference
has upper bound, maximizer, and coherence, the five mechanism axioms characterize DA based
on the complete profile of induced distributional choice rules. -/
theorem theorem_5 {Student School : Type*} [Fintype Student] [DecidableEq Student]
    [Fintype School] [DecidableEq School] (M : Market Student School)
    (hstruct : ∀ c, HasUpperBound (M.schoolModel c) ∧
      HasMaximizer (M.schoolModel c) ∧ HasCoherence (M.schoolModel c))
    (φ : Mechanism Student School) (hφ : IsMechanism M φ) :
    (MechanismNonWasteful M φ ∧ MechanismDistributionallyMaximal M φ ∧
      MechanismIndividuallyRational φ ∧ StrategyProof φ ∧
      MechanismFreeOfJustifiedEnvy M φ) ↔
      IsDeferredAcceptanceMechanism (distributionalChoiceProfile M) φ := by sorry

end DistPrefMarket
