-- Prove2me | Theorems.hex_1c.hex_d8.Thm_RSGPaper_eig_compiler_correct
-- name    : RSGPaper.eig_compiler_correct
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T02:42:45.848548+00:00
-- url     : https://prove2.me/theorems/1cd8be55-7a5d-5919-9560-a1fc94142f36
-- title:
--   Correctness of the graph-word reduction to EIG recognition
-- statement:
--   For every binary input word, the compiler for Theorem 4.2 produces an encoding of a connected, vertex-transitive, bipartite, prime graph with a fourth-power-trivial exchange on every edge. That graph is edge-inversion geometric if and only if the input word belongs to the canonical 3-SAT language. A malformed word is compiled from a fixed unsatisfiable formula.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs v2, https://hexagonmath.org/2611.01261v2, Theorem 4.2 and Appendix A.

import Definitions.hex_00.hex_45.Def_rsg_paper_eig_compiler
open RSGRecognition RSGPaper

theorem RSGPaper.eig_compiler_correct : ∀ w, EIGGraphWord.Promise (EIGRuntime.reduce w) ∧ (threeSAT w ↔ eigLanguage (EIGRuntime.reduce w)) := by sorry
