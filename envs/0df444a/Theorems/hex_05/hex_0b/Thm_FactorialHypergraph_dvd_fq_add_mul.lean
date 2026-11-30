-- Prove2me | Theorems.hex_05.hex_0b.Thm_FactorialHypergraph_dvd_fq_add_mul
-- name    : FactorialHypergraph.dvd_fq_add_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:40.105547+00:00
-- url     : https://prove2.me/theorems/050b6437-5a28-4c93-88ce-360fd2a9f3e4
-- title:
--   Factorial Hypergraph: dvd fq add mul
-- statement:
--   `m` divides `f(a + m t)` whenever it divides `f(a)`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L45-L48
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Local.lean#L45-L48

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.dvd_fq_add_mul {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) : m ∣ fq (a + m * t) := by sorry
