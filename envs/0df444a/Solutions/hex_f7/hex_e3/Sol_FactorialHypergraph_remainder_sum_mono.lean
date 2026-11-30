-- Prove2me | solution 1 for FactorialHypergraph.remainder_sum_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:58.643045+00:00
-- url     : https://prove2.me/submissions/eec59b46-31f0-4b15-9746-d61040d0711b

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) {D₁ D₂ : ℝ}
    (h : D₁ ≤ D₂) :
    ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D₁), f d
      ≤ ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D₂), f d := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hf d)
  intro d hd
  obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hd1, le_trans hd2 h⟩
end FactorialHypergraph
