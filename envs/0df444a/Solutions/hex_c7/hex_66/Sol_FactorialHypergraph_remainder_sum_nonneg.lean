-- Prove2me | solution 1 for FactorialHypergraph.remainder_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:49:05.590386+00:00
-- url     : https://prove2.me/submissions/064bafb6-3ff0-438e-ac3d-e758a61f6712

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (P : Finset ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (rho : ℕ → ℝ) (X D : ℝ) :
    0 ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
        |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)| := by
  classical
  exact Finset.sum_nonneg (fun d _ => abs_nonneg _)
end FactorialHypergraph
