-- Prove2me | Theorems.hex_48.hex_39.Thm_P06_ExecutableSourceBackdoorDecisionReady
-- name    : P06_ExecutableSourceBackdoorDecisionReady
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:41:48.378208+00:00
-- url     : https://prove2.me/theorems/4839d5c3-4afe-57de-ada5-718bcdaaf6be
-- title:
--   Executable four-branch source-preserving backdoor decision
-- statement:
--   For a finite source-indexed width-at-most-three CNF, the concrete program returns a witness exactly when a size-at-most-k source-preserving strong two-occurrence backdoor exists. The ordered enumerator retains each valid source-index triple, including equal clause contents at distinct indices; its list has length at most N*n^3. Every generated edge has size at most four, the complete four-way search envelope is at most nodeBound(k)=1+4+...+4^k, and the semantic edge family has at most N*n^3 distinct edges.
-- source:
--   P06 source-preserving strong-backdoor candidate; local independently checked executable refinement. No originality claim.

import Definitions.hex_e9.hex_10.Def_P06_ExecutableSourceBackdoorModelReady

theorem P06_ExecutableSourceBackdoorDecisionReady {N n : Nat} (C : Fin n → Finset (SourcePreserving.Literal (Fin N))) (k : Nat) (hwidth : ∀ i, (C i).card ≤ 3) : ((SourcePreserving.FinIndexProgram.run C k).isSome ↔ ∃ B : Finset (Fin N), B.card ≤ k ∧ SourcePreserving.strongDoubleOccurrence B C) ∧ (SourcePreserving.FinIndexProgram.enumerateEdges C).length ≤ N * n * n * n ∧ (∀ E ∈ SourcePreserving.FinIndexProgram.enumerateEdges C, E.length ≤ 4) ∧ SourcePreserving.FinIndexProgram.worstCalls k (SourcePreserving.FinIndexProgram.enumerateEdges C) ≤ RankFourSearch.nodeBound k ∧ (P06_ExecutableSourceBackdoorModelReady C).card ≤ Fintype.card (Fin N) * n * n * n := by sorry
