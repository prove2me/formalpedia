-- Prove2me | solution 1 for FactorialHypergraph.level_max_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:19.777125+00:00
-- url     : https://prove2.me/submissions/dee14514-e720-429a-bc3b-797f598ef759

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} (hne : P.Nonempty) {z D : ℝ}
    (hPle : ∀ ℓ ∈ P, ((ℓ : ℕ) : ℝ) ≤ z) (hD : z ^ (10 : ℕ) ≤ D) :
    ((P.max' hne : ℕ) : ℝ) ^ (10 : ℕ) ≤ z ^ (10 : ℕ) ∧
      ((P.max' hne : ℕ) : ℝ) ^ (10 : ℕ) ≤ D := by
  have hy : ((P.max' hne : ℕ) : ℝ) ≤ z := hPle _ (P.max'_mem hne)
  have hy0 : (0 : ℝ) ≤ ((P.max' hne : ℕ) : ℝ) := by positivity
  have h1 : ((P.max' hne : ℕ) : ℝ) ^ (10 : ℕ) ≤ z ^ (10 : ℕ) := by gcongr
  exact ⟨h1, le_trans h1 hD⟩
end FactorialHypergraph
