-- Prove2me | solution 1 for FactorialHypergraph.log_le_two_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:26:13.276142+00:00
-- url     : https://prove2.me/submissions/4ef396a9-9d22-4908-b121-56e6d43adb8c

import Mathlib
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hsq : Real.sqrt t > 0 := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt (le_of_lt ht)
  linarith
end FactorialHypergraph
