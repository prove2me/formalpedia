-- Prove2me | Theorems.hex_3d.hex_cc.Thm_FactorialHypergraph_not_dvd_deriv_of_dvd_fq
-- name    : FactorialHypergraph.not_dvd_deriv_of_dvd_fq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:22.613057+00:00
-- url     : https://prove2.me/theorems/3dcce8d1-487c-55f9-95e5-7c92c6fbe345
-- title:
--   Factorial Hypergraph: not dvd deriv of dvd fq
-- statement:
--   Every root of `f` modulo a prime `p ≠ 5` is simple: `p ∤ f'(i) = 2i + 3`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L108-L117
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/QuadraticRoots.lean#L108-L117

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.not_dvd_deriv_of_dvd_fq {p i : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (h : p ∣ fq i) :
    ¬ p ∣ (2 * i + 3) := by sorry
