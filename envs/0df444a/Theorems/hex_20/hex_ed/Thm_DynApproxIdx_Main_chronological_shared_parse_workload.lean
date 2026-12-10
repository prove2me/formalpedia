-- Prove2me | Theorems.hex_20.hex_ed.Thm_DynApproxIdx_Main_chronological_shared_parse_workload
-- name    : DynApproxIdx.Main.chronological_shared_parse_workload
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T10:34:03.239496+00:00
-- url     : https://prove2.me/theorems/20ed7b2b-3308-56fc-881b-73b656740a94
-- title:
--   A chronological memoized parse of requested words attains the simultaneous workload depth bound
-- statement:
--   Parse a sequence of requested words one at a time. At each round, scan only the run-compressed word and consult the cached side for its round and canonical identifier. The resulting decision trace requests at most the round count times the sum of input lengths. For every fixed choice of bits it gives exactly the simultaneous forest parse. For any requested words drawn, with any multiplicities and in any order, from the workload family, the probability on the actual word tape that any word is unfinished after the prescribed logarithmic number of rounds is at most the inverse scale to the requested power.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized partitions across the parse of an oblivious workload.

import Definitions.hex_1b.hex_e9.Def_DynApproxIdx_Main_OnlineParseTranscript

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.OnlineParseTranscript DynApproxIdx.Main.DeferredParseSides DynApproxIdx.Main.ForestPartitionTape

theorem chronological_shared_parse_workload :
    (∀ (U : Finset ParseSymbol) (r : ℕ) (f : ParseForest),depth (batch U r f).plan ≤ r*(f.map List.length).sum ∧
      ∀ e : World (Fin r × ↥U),(batch U r f).eval e=simulate U r (fun i x=>e (i,x)) f) ∧
    ∀ (k s b : ℕ) (ops : List Op),1 ≤ k → RestrictedSeq k s ops →
      let f:=workloadForest s ops
      let r:=3*((b+16)*Nat.clog 2 s)
      let U:=possibleSymbols r f
      ∀ (requested : ParseForest), (∀x∈requested,x∈f) → ∀ (n w : ℕ) (addr : Fin n→ℕ),
        Function.Injective addr → 0<w → r*(requested.map List.length).sum ≤ n →
        DynBrooks.coinMeasure w {ω | 0<forestEdges (fromTape addr (batch U r requested) ω)} ≤ ENNReal.ofReal (1/(s:ℝ)^b) := by sorry
end DynApproxIdx.Main
