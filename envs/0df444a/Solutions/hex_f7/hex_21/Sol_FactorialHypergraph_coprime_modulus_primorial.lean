-- Prove2me | solution 1 for FactorialHypergraph.coprime_modulus_primorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:56:05.298286+00:00
-- url     : https://prove2.me/submissions/4314aa38-092d-4a05-8ef1-552e12c511e3

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Theorems.hex_63.hex_36.Thm_FactorialHypergraph_RainbowCover_modulus_eq_prod


set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
namespace FactorialHypergraph
theorem _root_.solution (C : RainbowCover L) :
    Nat.Coprime C.modulus (primorial L) := by
  rw [RainbowCover.modulus_eq_prod]
  refine Nat.Coprime.prod_left ?_
  intro q hq
  have hqp : Nat.Prime q := C.prime_mem q hq
  have hqL : L < q := C.lt_mem q hq
  rw [Nat.Prime.coprime_iff_not_dvd hqp]
  intro hdvd
  obtain ⟨p, hp, hpq⟩ := (Nat.prime_iff.mp hqp).exists_mem_finset_dvd hdvd
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  have : q ≤ p := Nat.le_of_dvd hp.2.pos hpq
  omega
end FactorialHypergraph
