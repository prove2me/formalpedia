-- Prove2me | Theorems.hex_07.hex_48.Thm_DemandTypeContracts_corollary_5_2
-- name    : DemandTypeContracts.corollary_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:23.440353+00:00
-- url     : https://prove2.me/theorems/07487855-6fef-5043-8020-c0ce0a2735c4
-- title:
--   Corollary 5.2 — optimal contracts for succinct ASC subclasses
-- statement:
--   If a succinct demand-type family is contained in ASC, one uniform program of the unit-cost real-RAM with a value oracle, given the nonnegative cost vector and value-oracle access to a success-probability function f of the family, halts within a polynomial in n number of steps with an optimal linear contract (under the paper's principal-favouring tie-breaking).
--
--   Differences from the source:
--   - encoding: computable in polynomial time with value-oracle access → one uniform program of an explicit unit-cost real-RAM with a value oracle, output in register R 0; reason: the paper leaves the machine model implicit; the real-RAM changes no instance
--   - generalization: a succinct demand-type family (exact within the paper's monotone set functions) → a family with an exact cover family over all nonnegative set functions or over the monotone ones; reason: either reading gives f ∈ Ctype(V_n); it specializes to the source claim
--   - reading: a success probability function f : 2^[n] → [0,1] (p. 6) → a monotone function with values in [0,1] (IsSuccessProbability); reason: the paper states on p. 7 that it focuses on monotone set functions; this is the standing universe of every result
-- source:
--   arXiv:2604.15125v1, Corollary 5.2, p. 18

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Corollary 5.2, p. 18: one uniform program, given the cost vector as
its real input and value-oracle access to a success-probability function `f ∈ C`, halts within
polynomially many steps with an optimal linear contract in register `R 0`. -/
theorem corollary_5_2 :
    ∀ (C : ClassFamily) (V : CoverFamily), IsSuccinct C V →
      (∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n → IsASC f) →
      ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n →
        IsSuccessProbability f → ∀ c : Price n, priceNonnegative c →
          let s := P.after (⟨f, List.ofFn c, []⟩ : OracleInput n) (a * (n + 1) ^ d)
          P.IsHalted s ∧ IsOptimalContract f c (s.realReg 0) := by sorry

end DemandTypeContracts
