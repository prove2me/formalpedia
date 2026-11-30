-- Prove2me | solution 2 for FactorialHypergraph.hFactor_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:01:46.487685+00:00
-- url     : https://prove2.me/submissions/2868143b-a52e-4c6b-8839-cc17c9c3292b

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {m : ℕ} : 0 ≤ hFactor m := by
  unfold hFactor
  apply Finset.prod_nonneg
  intro p hp
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.1.1.two_le
  have : (2:ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
  exact inv_nonneg.2 (by linarith)

