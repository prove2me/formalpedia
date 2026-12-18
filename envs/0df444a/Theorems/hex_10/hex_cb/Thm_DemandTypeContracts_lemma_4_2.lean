-- Prove2me | Theorems.hex_10.hex_cb.Thm_DemandTypeContracts_lemma_4_2
-- name    : DemandTypeContracts.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:10.752269+00:00
-- url     : https://prove2.me/theorems/10cb3478-5e91-5cdb-9bb7-76db5b485a2e
-- title:
--   Lemma 4.2 — co-null perturbation preserves the critical count
-- statement:
--   For a success-probability function (monotone, values in [0,1]) and a set U of nonnegative cost vectors that omits only a Lebesgue-null part of the nonnegative orthant, every nonnegative cost vector c has some ĉ in U with at least as many critical values; both critical-value sets are finite.
--
--   Differences from the source:
--   - encoding: "at least as many critical points" → both finite critical-value sets compared by cardinality; reason: Set.ncard needs finiteness, which holds since finitely many lines form the upper envelope
--   - reading: a success probability function f : 2^[n] → [0,1] (p. 6) → a monotone function with values in [0,1] (IsSuccessProbability); reason: the paper states on p. 7 that it focuses on monotone set functions; this is the standing universe of every result
-- source:
--   arXiv:2604.15125v1, Lemma 4.2, p. 16

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open MeasureTheory

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 4.2, p. 16. -/
theorem lemma_4_2 :
    ∀ {n : ℕ}, 0 < n → ∀ (f : Valuation n) (U : Set (Price n)),
      IsSuccessProbability f →
      (∀ chat ∈ U, priceNonnegative chat) →
      volume {c : Price n | priceNonnegative c ∧ c ∉ U} = 0 →
      ∀ c, priceNonnegative c → ∃ chat ∈ U, priceNonnegative chat ∧
        (criticalValues f c).Finite ∧ (criticalValues f chat).Finite ∧
        (criticalValues f c).ncard ≤ (criticalValues f chat).ncard := by sorry

end DemandTypeContracts
