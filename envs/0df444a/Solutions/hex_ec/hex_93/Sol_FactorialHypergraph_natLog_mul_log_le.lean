-- Prove2me | solution 1 for FactorialHypergraph.natLog_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:28.516068+00:00
-- url     : https://prove2.me/submissions/c0a0244e-3ce1-4b6c-89f4-7912e561b6f8

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_35.hex_a1.Thm_FactorialHypergraph_fq_pos
import Theorems.hex_84.hex_f3.Thm_FactorialHypergraph_fq_ne_zero
import Theorems.hex_2c.hex_0c.Thm_FactorialHypergraph_fq_le_cube

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p N : ℕ} (hp : p.Prime) (hN : 4 ≤ N) :
    ((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p ≤ 3 * Real.log N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have h1 : (p : ℝ) ^ (Nat.log p (fq N)) ≤ (fq N : ℝ) := by
    have := Nat.pow_log_le_self p (fq_ne_zero N)
    exact_mod_cast this
  have hppos : (0 : ℝ) < (p : ℝ) := by
    have : (0 : ℕ) < p := hp.pos
    exact_mod_cast this
  have h2 : ((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p = Real.log ((p : ℝ) ^ (Nat.log p (fq N))) := by
    rw [Real.log_pow]
  have h3 : Real.log ((p : ℝ) ^ (Nat.log p (fq N))) ≤ Real.log (fq N : ℝ) :=
    Real.log_le_log (by positivity) h1
  have h4 : (fq N : ℝ) ≤ (N : ℝ) ^ 3 := by exact_mod_cast fq_le_cube hN
  have h5 : Real.log (fq N : ℝ) ≤ Real.log ((N : ℝ) ^ 3) := by
    refine Real.log_le_log ?_ h4
    have : (0 : ℕ) < fq N := fq_pos N
    exact_mod_cast this
  rw [Real.log_pow] at h5
  push_cast at h5
  linarith
end FactorialHypergraph
