-- Prove2me | solution 1 for FactorialHypergraph.log_log_le_two_sqrt_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:55.640171+00:00
-- url     : https://prove2.me/submissions/61e93ec7-60b3-4cfd-9332-4c48fdfc2d54

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Theorems.hex_e4.hex_f2.Thm_FactorialHypergraph_log_le_two_sqrt

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) :=
  log_le_two_sqrt (Real.log_pos hx)
end FactorialHypergraph
