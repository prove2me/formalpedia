-- Prove2me | Theorems.hex_48.hex_a4.Thm_ssc_ham_cycle_sparsification
-- name    : ssc_ham_cycle_sparsification
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:57.561602+00:00
-- url     : https://prove2.me/theorems/48a42d71-64de-5539-af6f-91be995643ab
-- title:
--   Hamiltonicity-preserving sparsification of an actual directed graph
-- statement:
--   For every directed graph on N=n+1 vertices and 0 < ell <= N/2, there are fewer than d^ell subgraphs on the same vertex set, each with fewer than 2 ell d edges, for d=4(exp(1)N/ell)^2. A directed Hamiltonian cycle exists exactly when it exists in one of the subgraphs. This theorem concerns existence and preservation.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, alternative proof of the sparsification bound, p. 10

import Definitions.hex_18.hex_52.Def_SscArcLabels
import Mathlib.Analysis.Complex.ExponentialBounds

open Ssc Ssc.HamCuts

theorem ssc_ham_cycle_sparsification {n ell : ℕ} (E : Arcs (n+1)) (pos : 0<ell) (half : ell≤(n+1)/2) :
    let d := 4*(Real.exp 1*(n+1 : ℕ)/ell)^2
    ∃ K : Finset (Arcs (n+1)), (K.card : ℝ)<d^ell ∧
      (∀ C∈K, C⊆E ∧ (C.card : ℝ)<2*ell*d) ∧
      (Hamiltonian E ↔ ∃ C∈K, Hamiltonian C) := by sorry
