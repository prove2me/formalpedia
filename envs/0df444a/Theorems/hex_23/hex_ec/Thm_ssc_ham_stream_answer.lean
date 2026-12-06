-- Prove2me | Theorems.hex_23.hex_ec.Thm_ssc_ham_stream_answer
-- name    : ssc_ham_stream_answer
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:34.001095+00:00
-- url     : https://prove2.me/theorems/23ec3c6e-d0b0-5f04-9b5f-2526316ad20f
-- title:
--   Correctness on the original directed graph
-- statement:
--   The disjunction computed on the actual output of sparsification decides whether the original graph has a directed Hamiltonian cycle.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Sections 5.1 and 5.2

import Definitions.hex_34.hex_01.Def_SscHamCheckRun
import Definitions.hex_08.hex_a5.Def_SscHamOriginal
import Definitions.hex_75.hex_22.Def_SscTourWitness
open Ssc Ssc.TourSearch Ssc.HamOriginal

theorem ssc_ham_stream_answer {n : ℕ} (E : Arcs (n+1)) : HamOriginal.result E=true ↔ Hamiltonian E := by sorry
