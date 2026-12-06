-- Prove2me | Theorems.hex_36.hex_cc.Thm_ssc_tm_run_reaches
-- name    : ssc_tm_run_reaches
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:22.03989+00:00
-- url     : https://prove2.me/theorems/36ccaf9f-6e51-5c0a-a2a8-c3d7d0efa239
-- title:
--   Counted transitions give a run of Mathlib's Turing machine
-- statement:
--   If the transition-counting execution reaches a configuration in $t$ successful moves from the encoded input, that configuration is reachable in Mathlib's deterministic one-tape machine semantics.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Computational model for Theorems 1.1 and 1.2

import Definitions.hex_cd.hex_b0.Def_SscMachines

theorem ssc_tm_run_reaches {q : ℕ} (M : Ssc.Machine q) (input : List Ssc.Symbol)
    {t : ℕ} {c : Ssc.Cfg q} {p : ℤ} (h : Ssc.after M input t = some (c,p)) :
    Turing.TM0.Reaches M (Turing.TM0.init input) c := by sorry
