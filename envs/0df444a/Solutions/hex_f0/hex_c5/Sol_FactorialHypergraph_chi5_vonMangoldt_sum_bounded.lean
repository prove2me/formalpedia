-- Prove2me | solution 1 for FactorialHypergraph.chi5_vonMangoldt_sum_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:36.760203+00:00
-- url     : https://prove2.me/submissions/bf54e473-82d9-484e-9d8e-1b56151321ae

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_0f.hex_5f.Thm_FactorialHypergraph_abs_U_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |∑ n ∈ Finset.Icc 1 N, chi5 n * ArithmeticFunction.vonMangoldt n / n| ≤ C :=
  ⟨12 * (2 + 2 * (Real.log 4 + 4)), by
    have h : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    nlinarith, fun N => abs_U_le N⟩
end FactorialHypergraph
