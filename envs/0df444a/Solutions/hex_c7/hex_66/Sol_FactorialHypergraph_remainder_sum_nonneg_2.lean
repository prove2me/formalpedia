-- Prove2me | solution 2 for FactorialHypergraph.remainder_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:36:59.166971+00:00
-- url     : https://prove2.me/submissions/b3ff63d2-e847-4789-891b-495783cc3351

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem solution (P : Finset ℕ) (A : Finset ℕ) (a : ℕ → ℝ) (rho : ℕ → ℝ) (X D : ℝ) :
    0 ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
        |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)| := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
